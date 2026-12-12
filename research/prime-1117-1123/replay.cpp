// Independent reader: forward sums, one forced placement at a time, largest x first.
// C++20 standard library only. No look-ahead, pivot choice, or Python dependencies.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

using Word = std::uint64_t;
constexpr int words = 18;
using Bits = std::array<Word, words>;
struct State { Bits pending{}; std::array<Bits, 3> sum{}; };

struct Checker {
    int target;
    std::ifstream in;
    std::uint64_t pivots = 0, forced = 0;
    Bits window{};

    explicit Checker(int n, const char* file) : target(n), in(file, std::ios::binary) {
        if (n < 2 || n >= 64 * words || !in) throw std::runtime_error("invalid target or input file");
        for (int i=0; i<=n; ++i) window[i/64] |= Word{1} << (i%64);
    }

    void put(State& s, int x, int colour) const {
        int pos = target-x, q = x/64, r = x%64;
        s.pending[pos/64] &= ~(Word{1} << (pos%64));
        Bits& a = s.sum[colour];
        for (int i=words-1; i>=q; --i) {
            Word shifted = a[i-q] << r;
            if (r && i>q) shifted |= a[i-q-1] >> (64-r);
            a[i] |= shifted & window[i];
        }
    }

    bool propagate(State& s) {
        for (;;) {
            int pos = -1;
            for (int i=0; i<words; ++i) {
                Word avail=s.pending[i], a=s.sum[0][i], b=s.sum[1][i], c=s.sum[2][i];
                if (avail & a & b & c) return false;
                Word single = avail & ((a&b)|(b&c)|(a&c));
                if (single && pos<0) pos=64*i+std::countr_zero(single);
            }
            if (pos<0) return true;
            Word bit = Word{1} << (pos%64);
            int colour = !(s.sum[0][pos/64]&bit) ? 0 : !(s.sum[1][pos/64]&bit) ? 1 : 2;
            put(s, target-pos, colour);
            ++forced;
        }
    }

    void visit(const State& s) {
        int lo=in.get(), hi=in.get();
        if (lo<0 || hi<0) throw std::runtime_error("certificate ended before the open branch");
        int x=lo+256*hi, pos=target-x;
        if (x<=0 || x>=target || !(s.pending[pos/64] & (Word{1} << (pos%64))))
            throw std::runtime_error("invalid or already assigned pivot");
        ++pivots;
        for (int j=0; j<3; ++j) {
            bool duplicate=false;
            for (int t=0; t<j; ++t) if (s.sum[t]==s.sum[j]) duplicate=true;
            if (duplicate || (s.sum[j][pos/64] & (Word{1} << (pos%64)))) continue;
            State child=s;
            put(child,x,j);
            if (propagate(child)) visit(child);
        }
    }

    void run() {
        State s{};
        for (int x=1; x<target; ++x) {
            int p=target-x;
            s.pending[p/64] |= Word{1} << (p%64);
        }
        for (Bits& colour:s.sum) colour[0]=1;
        visit(s);
        if (in.get()!=std::char_traits<char>::eof()) throw std::runtime_error("unused certificate suffix");
        if (in.bad()) throw std::runtime_error("file read error");
        std::cout << "exhaustive: target=" << target << " pivots=" << pivots
                  << " forced=" << forced << "\n";
    }
};

int main(int argc,char** argv) {
    if (argc!=3) { std::cerr << "usage: replay TARGET PIVOTS.bin\n"; return 2; }
    try { Checker(std::stoi(argv[1]),argv[2]).run(); }
    catch (const std::exception& e) { std::cerr << e.what() << "\n"; return 1; }
}
