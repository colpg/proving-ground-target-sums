"""Use a sound subfamily of the partitions, not a relaxation that asserts SAT proves avoidance.
Enumerate any subset of [1,b], followed by two larger elements u<v. A checker
validates each distinct-part sum and reconstructs its clauses. No colour fixing.
UNSAT is verified by LRAT; SAT is a counterexample only after a full subset-sum check.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from subprocess import run,TimeoutExpired
from hashlib import sha256
import argparse,json,shutil,time

def sample(n,b):
    for k in range(b+1):
        for pre in combinations(range(1,b+1),k):
            rem=n-sum(pre)
            for u in range((pre[-1] if pre else 0)+1,(rem-1)//2+1):
                yield (*pre,u,rem-u)

def short(rem,lo,k):
    if k==1:
        if rem>=lo: yield (rem,)
        return
    for x in range(lo,(rem-k*(k-1)//2)//k+1):
        for t in short(rem-x,x+1,k-1):yield (x,*t)

def one(n,b,checker,sec,keep=None):
    st=time.monotonic()
    v=lambda x,j: (j*(n-1)+x)
    rows=[[v(i,j) for j in range(3)] for i in range(1,n)]
    # Include the complete short partitions to avoid missing obstructions
    # concentrated near fractions of n, far from the small prefix.
    edges=sorted(set(sample(n,b)).union(*(short(n,1,k) for k in (2,3,4,5))))
    for e in edges:
        assert sum(e)==n and 0<e[0] and e[-1]<n and all(x<y for x,y in zip(e,e[1:]))
        rows.extend([[-v(i,j) for i in e] for j in range(3)])
    data=(f'p cnf {3*(n-1)} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows)).encode()
    res={'n':n,'b':b,'edges':len(edges),'cnf_sha256':sha256(data).hexdigest()}
    with TemporaryDirectory() as tmp:
        cd=Path(tmp);(cd/'in.cnf').write_bytes(data)
        try:
            p=run(['cadical','-q','--lrat','--no-binary','in.cnf','raw.lrat'],cwd=cd,timeout=sec,capture_output=True,text=True)
        except TimeoutExpired: return dict(res,status='timeout')
        if p.returncode==20:
            for files in (['raw.lrat','cert.lrat'],['cert.lrat']):
                vr=run([checker,'--rup','in.cnf',*files],cwd=cd,capture_output=True,text=True,timeout=sec)
                if vr.returncode not in (20,0) or 's VERIFIED' not in vr.stdout.splitlines(): raise RuntimeError(vr.stdout)
            cert=(cd/'cert.lrat').read_bytes()
            res.update(status='excluded-verified',bytes=len(cert),cert_sha256=sha256(cert).hexdigest())
            if keep:
                path=Path(keep)/f'{n}-{b}';path.mkdir(exist_ok=True,parents=True)
                for f in ('in.cnf','cert.lrat'): shutil.copyfile(cd/f,path/f)
        elif p.returncode==10:
            model={int(s) for ln in p.stdout.splitlines() if ln.startswith('v ') for s in ln.split()[1:] if int(s)>0}
            color=[next(j for j in range(3) if v(i,j) in model) for i in range(1,n)]
            sums=[1,1,1]
            for i,j in enumerate(color,1): sums[j]|=sums[j]<<i
            if any((s>>n)&1 for s in sums):res['status']='inconclusive-subfamily'
            else:res.update(status='counterexample-witness',witness=color)
        else: raise RuntimeError((p.returncode,p.stderr))
    return dict(res,seconds=round(time.monotonic()-st,3))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int);p.add_argument('hi',type=int)
    p.add_argument('checker');p.add_argument('--b',type=int,default=6)
    p.add_argument('--sec',type=int,default=10);p.add_argument('--keep')
    args=p.parse_args()
    for n in range(args.lo,args.hi+1):
        print(json.dumps(one(n,args.b,args.checker,args.sec,args.keep)),flush=True)
