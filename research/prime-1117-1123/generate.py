"""Generate a preorder binary certificate; a new pivot is 2 little-endian bytes.

Usage: python3 generate.py TARGET OUTPUT [--seed 14]. An avoiding colouring is
not a contradiction and produces no certificate.
"""
import argparse
import random
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def propagate(unused, masks):
    # Bit p in a colour mask means its earlier values have a subset summing to
    # TARGET-p. Thus assigning p to that colour would immediately hit TARGET.
    while True:
        a, b, c = masks
        if unused & a & b & c:
            return None
        forced = (unused & b & c, unused & c & a, unused & a & b)
        if not any(forced):
            return unused, masks
        after = []
        for j, batch in enumerate(forced):
            unused ^= batch
            m = masks[j]
            for x in bits(batch):
                if m & (1 << x):
                    return None
                m |= m >> x
            after.append(m)
        masks = tuple(after)


def generate(n, seed):
    rng = random.Random(seed)
    stream = bytearray()

    def visit(unused, masks, depth):
        if not unused:
            raise ValueError("an avoiding assignment survives")
        if not depth:
            pivots = [n // 4 or 1]
        else:
            a, b, c = masks
            sites = (unused & (a | b | c)) or unused
            fractions = ([.2,.3,.4,.5,.6,.7,.8] if depth >= 3 else
                         [.17,.24,.31,.36,.40,.43,.49,.53,.58,.63,.72,.83])
            pivots = []
            for frac in fractions:
                x = int(n * frac)
                lo, hi = sites & ((1 << (x + 1)) - 1), sites >> x
                if lo:
                    pivots.append(lo.bit_length() - 1)
                if hi:
                    pivots.append(x + (hi & -hi).bit_length() - 1)
            if depth <= 4:
                for div in (2,3,4,5,6,7,8):
                    v = n // div
                    pivots.extend(x for x in (v-1,v,v+1,2*v+1)
                                  if x > 0 and unused & (1 << x))
            pivots.extend([sites.bit_length()-1, (sites & -sites).bit_length()-1])
            pivots = list(dict.fromkeys(pivots))
            if depth > 5 and len(pivots) > 30:
                rng.shuffle(pivots)
                pivots = pivots[:30]

        best = None
        for x in pivots:
            children, strengths = [], []
            for j, m in enumerate(masks):
                if m in masks[:j] or m & (1 << x):
                    continue
                updated = masks[:j] + (m | (m >> x),) + masks[j+1:]
                child = propagate(unused ^ (1 << x), updated)
                if child is not None:
                    children.append(child)
                    u, (a,b,c) = child
                    strengths.append((n-u.bit_count())*28 +
                                     (u & (a|b|c)).bit_count()*3 +
                                     a.bit_count()+b.bit_count()+c.bit_count())
            score = (-len(children), min(strengths, default=999999), sum(strengths))
            if best is None or score > best:
                best, pivot, branches = score, x, children
            if not children:
                break
        stream.extend(pivot.to_bytes(2, "little"))
        for u, m in branches:
            visit(u, m, depth+1)

    visit((1 << n)-2, (1 << n,)*3, 0)
    return stream


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("target", type=int, choices=(101,1117,1123))
    p.add_argument("output", type=Path)
    p.add_argument("--seed", type=int, default=14)
    args = p.parse_args()
    data = generate(args.target, args.seed)
    with args.output.open("xb") as out:
        out.write(data)
    print(f"target {args.target}: {len(data)//2:,} pivots")
