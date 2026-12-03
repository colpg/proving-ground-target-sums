"""Check the two bridging intervals with integers; stdin: r and pi(2**r) per line."""
from math import isqrt
import sys

counts = dict(tuple(map(int, line.split())) for line in sys.stdin if line.strip())
if counts != {35: 1480206279, 37: 5586502348, 38: 10866266172, 39: 21151907950}:
    raise ValueError("The four prime counts differ from the note")

def ceil_sqrt_fraction(a, b):
    q = isqrt(a // b)
    return q if b*q*q == a else q+1

ends = []
for r, s, reserve in [(38, 35, 2707000000), (39, 37, 3878000000)]:
    m, low = 1 << r, 1 << s
    # ln(2) < 7/10; r*ln(2) > 25.
    needed = ceil_sqrt_fraction(10**6 * 7*r*m, 10) + ceil_sqrt_fraction(16*m, 1)
    if needed > reserve:
        raise ValueError("Insufficient reserve")
    colour = (counts[r] - counts[s]+2)//3
    k = colour-reserve
    if k <= 0:
        raise ValueError("Empty final block")
    end = k*(low+2*reserve+k)
    ends.append(end)
    print(f"r={r}, colour={colour}, reserve={reserve}, k={k}, upper={end}")
if ends[0]**2 < 40**2 * 2**(3*39) or ends[1] < 2**67:
    raise ValueError("Gap before the next interval")
print("Together with the paper tail: all integer targets from", 40*2**57)
