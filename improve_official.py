"""Generate a rational certificate close to the exact optimum, using only allowed cuts.
Numerical choices are verified by the original checker at the end.
Usage: python improve_official.py /path/to/task/tests/verifier
"""
import sys,json
from pathlib import Path
from fractions import Fraction as Q
from math import comb,lcm
from verify_optimal import bern_int,bisect,peval,P,base,graw
sys.path.insert(0,sys.argv[1]);import check as c
root=Path(__file__).resolve().parent
z=list(map(Q,json.loads((root/'root_center.json').read_text())['center']))
# limit denominator to 10^30 for scaled variables; round exactly to grid
z=[Q(round(v*10**30),10**30) for v in z]
xs=[j*(j+1) for j in range(0,256,2)];X0=256*257
p=[peval(P,x) for x in xs];ps=[sum(P[k]*comb(k,i)*X0**(k-i) for k in range(i,len(P))) for i in range(len(P))]
# Put close rational cuts on both sides of the two double zeros.
# Rounding uncertainty is much smaller than these margins.
for guard in [Q(1,10**i) for i in (24,22,20,18,16,14,12,10,8,6,4)]:
    lam=[v*10**5 for v in z[:3]];lam[0]-=guard;eta=z[3]*100;beta=z[4]/10**76
    rows=c.energy_polynomials(lam,eta)
    polys=[]
    for x,n in zip(xs,p):
        a=[sum(rows[i][k]*x**i for i in range(3)) for k in range(29)];a[0]+=beta*n;polys.append(a)
    for i in range(3):
        a=[sum(rows[k][d]*comb(k,i)*X0**(k-i) for k in range(i,3)) for d in range(29)];a[0]+=beta*ps[i];polys.append(a)
    edges=[Q(1,100),Q(1)]
    for y in z[9:]:
        n=(y*10**11).__floor__();edges+=[Q(n,10**11),Q(n+1,10**11)]
    edges.sort();bad=[]
    def certify(l,r):
        for a in polys:
            b=bern_int(a,l,r)
            if min(b)<0:return False
        return True
    # exact checker-equivalent degree 28 Bernstein; avoid exploding grid denominators
    stack=list(zip(edges,edges[1:]));good=[];fail=False
    while stack:
        l,r=stack.pop()
        if certify(l,r):good.append((l,r));continue
        mid=Q(round((l+r)*10**11/2),10**11)
        if not l<mid<r or len(stack)+len(good)+2>64:
            fail=True;break
        stack += [(l,mid),(mid,r)]
    if fail:
        print('guard',float(guard),'failed','segments',len(stack)+len(good),flush=True);continue
    edges=sorted(set(x for lr in good for x in lr));c.check_inequality(lam,eta,beta,edges,256)
    cert={'moment_weights':list(map(str,lam)),'slope_weight':str(eta),'null_weight':str(beta),'energy_cuts':list(map(str,edges[1:-1])),'tail_spin':256}
    (root/'submission/bound.json').write_text(json.dumps(cert,indent=2)+'\n');print('guard',str(guard),'segments',len(edges)-1,'official rational bound',str(Q(1,50)+2*eta+sum(v/Q(2*i+4) for i,v in enumerate(lam))),flush=True);break
else:raise RuntimeError('no improved official certificate')
