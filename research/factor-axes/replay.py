"""Check the census, controls and optional replay of two full-domain searches."""
import argparse,csv,itertools,math,subprocess
from pathlib import Path
def ensure(x,msg):
    if not x:raise SystemExit(msg)
def run(cmd):
    r=subprocess.run([str(x) for x in cmd],capture_output=True,text=True,check=True)
    return r.stdout.split()
def witness(n,col):
    if len(col)!=n-1 or set(col)-set("012"):return False
    sums=[1]*3
    for x,c in enumerate(col,1):
        k=int(c);sums[k]|=sums[k]<<x
    return all(not (s>>n)&1 for s in sums)
def controls(binary,extra):
    # Exhaustive literal enumeration of small colourings, independent of the C programs.
    for a,b in ((2,2),(2,3),(3,3),(2,5)):
        n=a*b
        expected=any(witness(n,''.join(t)) for t in itertools.product("012",repeat=n-1))
        r=run([binary,a,b,1000000,*extra]);ensure(int(r[0])==n and int(r[1])==int(expected),"control verdict")
        if expected:ensure(witness(n,r[3]),"invalid positive witness")
    ensure(run([binary,2,28,1,*extra])[1]=='2',"cap confused with exhaustion")
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--backward',type=Path);p.add_argument('--forward',type=Path)
    p.add_argument('--max-nodes',type=int,default=3000000,help='0 runs all rows')
    o=p.parse_args();ensure(o.max_nodes>=0,'negative limit')
    with Path(__file__).with_name('results.tsv').open() as f: rows=list(csv.DictReader(f,delimiter='\t'))
    targets=[n for n in range(56,2210) if any(n%d==0 for d in range(2,math.isqrt(n)+1)) and not any(n%d==0 for d in range(48,n))]
    ensure([int(r['n']) for r in rows]==targets and len(rows)==124,'not exactly the registered finite frontier')
    ensure(len([n for n in targets if n>=481])==45,'wrong size for the upper tail')
    for r in rows:
        n,a,b=(int(r[k]) for k in ('n','factor_a','factor_b'))
        ensure(a*b==n and a==next(k for k in range(2,n) if n%k==0) and b<=47,'bad factorisation')
        ensure(all(int(r[k])>0 for k in ('backward_nodes','forward_high_nodes')),'missing count')
    for opt,col,extra in ((o.backward,'backward_nodes',[]),(o.forward,'forward_high_nodes',[1])):
        if opt is None:continue
        binary=opt.resolve();controls(binary,extra);checked=0
        for r in rows:
            nodes=int(r[col])
            if o.max_nodes and nodes>o.max_nodes:continue
            got=run([binary,r['factor_a'],r['factor_b'],nodes,*extra])
            ensure(got==[r['n'],'0',str(nodes)],f"replay mismatch at {r['n']}: {got}")
            checked+=1
        print(f'{col}: controls passed; {checked} exhaustions reproduced.')
    print('Census: 124 primitive composite targets; 45 from 481 through 2209.')
if __name__=='__main__':main()
