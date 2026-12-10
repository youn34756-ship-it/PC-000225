from fractions import Fraction as Q
from math import factorial
import mpmath as mp
from pathlib import Path
import json
from verify_dual import crossing_coefficients, energy_coefficients
mp.mp.dps=90
q=lambda x:mp.mpf(x.numerator)/x.denominator if isinstance(x,Q) else mp.mpf(x)
N=crossing_coefficients()
js=(18,76,0,144)
ns=[q(sum(c*(j*(j+1))**i for i,c in enumerate(N)))/mp.mpf(10)**76 for j in js]
# dual weights in units 10^5, 10^5, 10^5, 100, 10^-76
sc=[mp.mpf(10)**5]*3+[mp.mpf(100),mp.mpf(10)**-76]
base=energy_coefficients([Q(0)]*3,Q(0))
diff=energy_coefficients([Q(0)]*3,Q(1))
ks=[[q(sum(row[i]*(j*(j+1))**i for i in range(3))) for row in base[20:]] for j in js]
gs=[[q(sum((a[i]-b[i])*(j*(j+1))**i for i in range(3))) for a,b in zip(base[22:],diff[22:])] for j in js]
def poly(a,y):return mp.polyval(a[::-1],y)
def dp(a,y):return poly([i*v for i,v in enumerate(a) if i],y)
def kernels(i,y):return poly(ks[i],y)/y**2,poly(gs[i],y),ns[i]/y**22

def F(*z):
    l0,l1,l2,et,b,*_=z; lam=[l0*sc[0],l1*sc[1],l2*sc[2]]; eta=et*100
    m=z[5:9]; ys=[mp.mpf('.01'),mp.mpf(1),z[9],z[10]]
    ker=[kernels(i,y) for i,y in enumerate(ys)]
    rs=[]
    for i,y in enumerate(ys):
        K,G,T=ker[i]
        rs.append((K-sum(l*y**(2*n+2) for n,l in enumerate(lam))-eta*G+b*T)/10**5)
    for i in (2,3):
        y=ys[i]; K,G,T=ker[i]
        rs.append((dp(ks[i],y)/y**2-2*K/y-sum((2*n+2)*l*y**(2*n+1) for n,l in enumerate(lam))-eta*dp(gs[i],y)-22*b*T/y)/10**5)
    rs += [sum(a*y**(2*n+2) for a,y in zip(m,ys))-mp.mpf(1)/(2*n+4) for n in range(3)]
    rs += [(sum(a*k[1] for a,k in zip(m,ker))-2)/100, sum(a*k[2] for a,k in zip(m,ker))/10000]
    return rs
old=json.loads(Path(__file__).with_name('submission').joinpath('bound.json').read_text()); w=[q(Q(t))/s for t,s in zip(old['moment_weights']+[old['slope_weight'],old['null_weight']],sc)]
z=mp.findroot(F,tuple(w+[mp.mpf(x) for x in ['.285','.04916','1.3052','.28','.122706','.804367']]),tol=mp.mpf('1e-85'),maxsteps=50)
print('residual',mp.nstr(max(abs(x) for x in F(*z)),8));print('root:')
for v in z:print(mp.nstr(v,82))
print('optimum',mp.nstr(mp.mpf('.02')+z[0]*1e5/4+z[1]*1e5/6+z[2]*1e5/8+2*z[3]*100,80))
# exact decimal center of the root box, not a claim of root validation.
Path(__file__).with_name('root_center.json').write_text(json.dumps({'center':[mp.nstr(v,75) for v in z]},indent=2)+'\n')
