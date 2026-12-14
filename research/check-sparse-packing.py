"""Independent, exact controls for the sparse-packing paper bound. Standard library only."""
from itertools import combinations_with_replacement, product
from math import comb, gcd


def volume(k, r, s):
    return sum(comb(k,j)*comb(k-j,h)*comb(r,j)*comb(s,h)
               for j in range(k+1) for h in range(k-j+1))


def sufficient(p, k):
    r = (p-1)//2
    return volume(k,r,p-1-r) > p**(k-1)


def signs(p, a):
    # For a fixed number of negatives, putting the largest residues there
    # minimizes *both* the remaining positive mass and the negative magnitude.
    for t in range(1, p):
        lifts = sorted((t*x % p, i) for i,x in enumerate(a))
        assert lifts[0][0] > 0
        pos, neg = 0, sum(p-x for x,_ in lifts)
        for h in range(len(a)+1):
            if pos < p and neg < p:
                return {i for _,i in lifts[:h]}
            if h < len(a):
                x,_ = lifts[h]
                pos += x
                neg -= p-x
    return None


def valid(p, a, reds):
    for wanted in (False, True):
        sums = set()
        for i,x in enumerate(a):
            if (i in reds) == wanted:
                sums |= {x % p} | {(v+x) % p for v in sums}
        if 0 in sums:
            return False
    return True


def main():
    for k in range(1,5):
        for r,s in product(range(4),repeat=2):
            direct = sum(sum(max(0,x) for x in v)<=r and sum(max(0,-x) for x in v)<=s
                         for v in product(range(-s,r+1),repeat=k))
            assert direct == volume(k,r,s)
    calls = 0
    for p in range(2,20):
        units = [x for x in range(1,p) if gcd(x,p)==1]
        for k in range(1,7):
            if not sufficient(p,k):
                continue
            for a in combinations_with_replacement(units,k):
                red = signs(p,a)
                assert red is not None and valid(p,a,red), (p,a,red)
                calls += 1
    # Three identical odd entries cannot be split into two classes mod 2
    # without one class containing a pair. A failed condition is not a refutation either.
    assert not sufficient(2,3) and not any(valid(2,[1,1,1],{i for i in range(3) if z >> i & 1}) for z in range(8))
    assert not sufficient(3,4) and valid(3,[1,1,1,1],{0,1})
    for p,k in [(59,6),(127,6),(401,7),(1009,8)]:
        assert sufficient(p,k) and not sufficient(p,k+1)
        assert all(sufficient(p,j) for j in range(1,k+1))
        print(p,k)
    print("64 exact shape counts;",calls,"constructive tuple checks; both out-of-bound controls passed")


if __name__ == "__main__":
    main()
