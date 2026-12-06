"""Emit DIMACS for colouring only 1..m to avoid monochromatic distinct sums equal to n."""
import sys

def encode(n, m):
    if not (1 <= m < n):
        raise ValueError("require 1 <= m < n")
    nv = 3*m
    clauses, prev = [], [{}, {}, {}]
    for x in range(1, m+1):
        colours = [3*(x-1)+i+1 for i in range(3)]
        clauses.append(colours)
        clauses.extend([-v, -w] for i, v in enumerate(colours) for w in colours[:i])
        nxt = [{}, {}, {}]
        for i, old in enumerate(prev):
            for s in range(1, min(n, x*(x+1)//2)+1):
                src, keep = old.get(s-x), old.get(s)
                if src is None and s != x:
                    if keep is not None:
                        nxt[i][s] = keep
                    continue
                if s == x and keep is None:
                    nxt[i][s] = colours[i]
                    continue
                nv += 1
                nxt[i][s] = nv
                if keep is not None:
                    clauses.append([-keep, nv])
                clauses.append(([-src] if src is not None else []) + [-colours[i], nv])
        prev = nxt
    clauses.append([1])
    for reach in prev:
        if n in reach:
            clauses.append([-reach[n]])
    return f"p cnf {nv} {len(clauses)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)

if __name__ == '__main__':
    print(encode(*map(int, sys.argv[1:])), end='')
