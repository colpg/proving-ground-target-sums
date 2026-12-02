"""Exact lower-half reachability encoding; any valid colouring extends to a model.
All original coefficients are 1: processing position x once enforces distinctness.
A common sum s below n/2 leaves n-s no available colour; a sum exactly n in
one class is forbidden. Conversely a lower-half assignment satisfying these
tests extends independently over the remaining positions (no two can sum to n).
"""
from pathlib import Path
from subprocess import run,TimeoutExpired
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,time,shutil

def build(n,r=3):
    k=n//2; nv=r*k; rows=[]; prev=[{} for _ in range(r)]
    def col(x,j):return r*(x-1)+j+1
    for x in range(1,k+1):
        colors=[col(x,j) for j in range(r)]
        rows.append(colors)
        rows.extend([[-colors[a],-colors[b]] for a in range(r) for b in range(a+1,r)])
        new=[{} for _ in range(r)]
        for j,E in enumerate(prev):
            R=new[j]; c=colors[j]
            for s in range(1,min(n,x*(x+1)//2)+1):
                old=E.get(s)
                add=E.get(s-x)
                if old is not None and add is None and s!=x:
                    R[s]=old;continue
                if s==x and old is None:
                    R[s]=c;continue
                if old is None and add is None and s!=x:continue
                nv+=1;R[s]=nv
                if old:rows.append([-old,nv])
                if s==x: rows.append([-c,nv])
                elif add: rows.append([-add,-c,nv])
        prev=new
    for j in range(r):
        if n in prev[j]:rows.append([-prev[j][n]])
    for s in range(1,(n-1)//2+1):
        if s in prev[0]:rows.append([-prev[j][s] for j in range(r)])
    return (f'p cnf {nv} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows)).encode()

def check(n,checker,sec,keep=None,r=3):
    start=time.monotonic();data=build(n,r);res={'n':n,'r':r,'cnf_sha256':sha256(data).hexdigest()}
    with TemporaryDirectory() as t:
        cd=Path(t);(cd/'case.cnf').write_bytes(data)
        try:p=run(['cadical','-q','--lrat','--no-binary','case.cnf','raw'],cwd=cd,timeout=sec,capture_output=True,text=True)
        except TimeoutExpired:return dict(res,status='timeout')
        if p.returncode==20:
            for fs in (['raw','trim'],['trim']):
                a=run([checker,'--rup','case.cnf',*fs],cwd=cd,text=True,capture_output=True,timeout=sec+10)
                if a.returncode not in (0,20) or 's VERIFIED' not in a.stdout.splitlines():raise RuntimeError(a.stdout)
            proof=(cd/'trim').read_bytes()
            res.update(status='excluded-verified',proof_sha256=sha256(proof).hexdigest(),bytes=len(proof))
            if keep:
                import gzip
                root=Path(keep);root.mkdir(exist_ok=True)
                for f in ('case.cnf','trim'):
                    (root/f'{n}-{f}.gz').write_bytes(gzip.compress((cd/f).read_bytes(),compresslevel=1,mtime=0))
        elif p.returncode==10:
            model={int(x) for l in p.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
            k=n//2; cs=[next(j for j in range(r) if r*(i-1)+j+1 in model) for i in range(1,k+1)]
            sums=[1]*r
            for i,j in enumerate(cs,1):sums[j]|=sums[j]<<i
            for y in range(k+1,n):
                cs.append(next(j for j in range(r) if not sums[j]>>(n-y)&1))
            for j in range(r):
                reach={0}
                for x,c in enumerate(cs,1):
                    if c==j:reach|={s+x for s in reach if s+x<=n}
                assert n not in reach
            res.update(status='avoidable-verified',witness=cs)
        else:raise RuntimeError(p.stderr)
    return dict(res,seconds=round(time.monotonic()-start,3))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int);p.add_argument('hi',type=int);p.add_argument('checker')
    p.add_argument('--sec',type=int,default=12);p.add_argument('--keep')
    p.add_argument('--colors',type=int,default=3)
    a=p.parse_args()
    for n in range(a.lo,a.hi+1):print(json.dumps(check(n,a.checker,a.sec,a.keep,r=a.colors)),flush=True)
