"""Exact algebraic primal-dual optimality certificate for the PC-225 moment model.
All verification uses integers and fractions, with directed rounding at a
fixed decimal scale. The candidate center is data, not an assumed solution.
No numerical solver or task verifier is used here.
"""
from fractions import Fraction as Q
from math import comb, lcm
from itertools import permutations
import json
from pathlib import Path
from verify_dual import crossing_coefficients, energy_coefficients
S=10**85
class I:
    __slots__=('l','h')
    def __init__(self,v=0):
        if isinstance(v,I): self.l,self.h=v.l,v.h;return
        q=Q(v)*S;self.l=q.numerator//q.denominator;self.h=-((-q.numerator)//q.denominator)
    @classmethod
    def bounds(cls,l,h):
        o=cls.__new__(cls);o.l,o.h=l,h;assert l<=h;return o
    def __add__(a,b):
        b=I(b);return I.bounds(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return I.bounds(-a.h,-a.l)
    def __sub__(a,b):return a+-I(b)
    def __rsub__(a,b):return I(b)+-a
    def __mul__(a,b):
        if isinstance(b,AD):return NotImplemented
        b=I(b);v=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I.bounds(min(v)//S,-((-max(v))//S))
    __rmul__=__mul__
    def inv(a):
        assert a.l>0 or a.h<0, 'division by interval containing zero'
        return I.bounds(S*S//a.h,-((-S*S)//a.l))
    def __truediv__(a,b):return a*I(b).inv()
    def __rtruediv__(a,b):return I(b)*a.inv()
    def __pow__(a,n):
        if n<0:return (a.inv())**(-n)
        if n==0:return I(1)
        if n==1:return a
        b=a**(n//2);return b*b if n%2==0 else b*b*a
    def norm(a):return max(abs(a.l),abs(a.h))
    def mid(a):return Q(a.l+a.h,2*S)
    def __repr__(a):return f'[{float(Q(a.l,S))}, {float(Q(a.h,S))}]'
NVAR=11
class AD:
    __slots__=('v','d')
    def __init__(self,v,d=None):self.v=I(v);self.d=[I(0)]*NVAR if d is None else d
    @staticmethod
    def co(v):return v if isinstance(v,AD) else AD(v)
    def __add__(a,b):
        b=AD.co(b);return AD(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
    __radd__=__add__
    def __neg__(a):return AD(-a.v,[-x for x in a.d])
    def __sub__(a,b):return a+-AD.co(b)
    def __rsub__(a,b):return AD.co(b)+-a
    def __mul__(a,b):
        b=AD.co(b);return AD(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.d,b.d)])
    __rmul__=__mul__
    def inv(a):
        v=a.v.inv();return AD(v,[-x*v*v for x in a.d])
    def __truediv__(a,b):return a*AD.co(b).inv()
    def __rtruediv__(a,b):return AD.co(b)*a.inv()
    def __pow__(a,n):
        if n==0:return AD(1)
        return AD(a.v**n,[n*a.v**(n-1)*x for x in a.d])
P=crossing_coefficients(); assert all(x.denominator==1 for x in P)
JS=(18,76,0,144)
base=energy_coefficients([Q(0)]*3,Q(0));diff=energy_coefficients([Q(0)]*3,Q(1))
graw=[[x-y for x,y in zip(a,b)] for a,b in zip(base,diff)]
def peval(a,y):
    v=0
    for x in a[::-1]:v=v*y+x
    return v
def poly_spin(rows,J):
    X=J*(J+1);return [sum(row[i]*X**i for i in range(3)) for row in rows]
ks=[poly_spin(base[20:],j) for j in JS];gs=[poly_spin(graw[22:],j) for j in JS]
ns=[peval(P,j*(j+1))/10**76 for j in JS]
def derivative(a):return [i*c for i,c in enumerate(a) if i]
def F(z):
    lam=[a*10**5 for a in z[:3]];eta=z[3]*100;b=z[4];m=z[5:9];ys=[z[9]*0+Q(1,100),z[9]*0+1,z[9],z[10]]
    k=[peval(ks[i],y)/y**2 for i,y in enumerate(ys)]
    g=[peval(gs[i],y) for i,y in enumerate(ys)]
    t=[ns[i]/y**22 for i,y in enumerate(ys)]
    out=[(k[i]-sum(l*y**(2*n+2) for n,l in enumerate(lam))-eta*g[i]+b*t[i])/10**5 for i,y in enumerate(ys)]
    for i in (2,3):
        y=ys[i];out.append((peval(derivative(ks[i]),y)/y**2-2*k[i]/y-sum((2*n+2)*l*y**(2*n+1) for n,l in enumerate(lam))-eta*peval(derivative(gs[i]),y)-22*b*t[i]/y)/10**5)
    out += [sum(a*y**(2*n+2) for a,y in zip(m,ys))-Q(1,2*n+4) for n in range(3)]
    out += [(sum(a*v for a,v in zip(m,g))-2)/100,sum(a*v for a,v in zip(m,t))/10000]
    return out

def jac(box):return [a.d for a in F([AD(x,[I(int(i==j)) for j in range(NVAR)]) for i,x in enumerate(box)])]
def inverse(M):
    a=[list(r)+[Q(i==j) for j in range(NVAR)] for i,r in enumerate(M)]
    for j in range(NVAR):
        k=max(range(j,NVAR),key=lambda i:abs(a[i][j]));a[j],a[k]=a[k],a[j]
        p=a[j][j]; assert p
        a[j]=[v/p for v in a[j]]
        for i in range(NVAR):
            if i!=j:
                p=a[i][j];a[i]=[v-p*w for v,w in zip(a[i],a[j])]
    return [r[NVAR:] for r in a]

def root_box():
    # Center is exactly rounded to the fixed grid. All arithmetic thereafter rigorous.
    raw=json.loads(Path(__file__).with_name('root_center.json').read_text())['center']
    c=[I(Q(v)) for v in raw];assert all(a.l==a.h for a in c)
    radius=10**(85-48);box=[I.bounds(x.l-radius,x.h+radius) for x in c]
    jac0=jac(c);A0=inverse([[a.mid() for a in r] for r in jac0]);A=[]
    for r in A0:
        A.append([I(Q(round(v*S),S)) for v in r])
    fc=F(c);JB=jac(box)
    residual=[sum(a*b for a,b in zip(r,fc)) for r in A]
    Jerr=[[I(int(i==j))-sum(A[i][k]*JB[k][j] for k in range(NVAR)) for j in range(NVAR)] for i in range(NVAR)]
    e=max(sum(a.norm() for a in r) for r in Jerr);d=max(a.norm() for a in residual)
    assert e < S and d*S+e*radius < radius*S
    print('Exact Banach certificate: PASS; contraction <',float(Q(e,S)), 'center correction <',float(Q(d,S)),flush=True)
    assert all(a.l>0 for a in box[4:9]);assert box[9].l>I(Q(1,100)).h and box[9].h<box[10].l<box[10].h<S
    return box

# Exact integer Bernstein subdivision for a polynomial with interval coefficients.
# Since y is nonnegative, use the lower endpoint of each power coefficient.
# Scale the exact rational polynomial to integer Bernstein coefficients;
# recurse at 1/2 using de Casteljau with integer common-denominator rescaling.
def bern_int(a,l,r):
    n=len(a)-1; w=r-l
    p=[sum(Q(a[k])*comb(k,j)*l**(k-j) for k in range(j,n+1))*w**j/comb(n,j) for j in range(n+1)]
    bs=[sum(p[j]*comb(i,j) for j in range(i+1)) for i in range(n+1)]
    den=lcm(*(x.denominator for x in bs));return [int(x*den) for x in bs]
def bisect(b):
    n=len(b)-1;left=[b[0]*2**n];right=[b[-1]*2**n]
    for i in range(1,n+1):
        b=[x+y for x,y in zip(b,b[1:])];left.append(b[0]*2**(n-i));right.append(b[-1]*2**(n-i))
    return left,right[::-1]
def certify(a,label):
    while len(a)>1 and a[-1].l==a[-1].h==0:a=a[:-1]
    b=bern_int([v.l for v in a],Q(1,100),Q(1));stack=[(b,0)];leaves=depth=0
    while stack:
        b,d=stack.pop();depth=max(d,depth)
        if min(b)>0:leaves+=1;continue
        assert b[0]>0 and b[-1]>0, ('negative endpoint lower polynomial',label,d)
        assert d<32, ('subdivision too deep',label)
        l,r=bisect(b);stack += [(l,d+1),(r,d+1)]
    return leaves,depth

def divide(a,r):
    # Synthetic quotient by (y-r). Remainder vanishes from the exact root equations.
    b=[I(0)]*(len(a)-1);b[-1]=a[-1]
    for i in range(len(b)-2,-1,-1):b[i]=a[i+1]+r*b[i+1]
    assert (a[0]+r*b[0]).l<=0<=(a[0]+r*b[0]).h
    return b

def dual_nonneg(z):
    lam=[v*10**5 for v in z[:3]];eta=z[3]*100;b=z[4]
    rows=[[I(v)-eta*I(g) for v,g in zip(row,gr)] for row,gr in zip(base,graw)]
    for n,v in enumerate(lam):rows[24+2*n][0]-=v
    leaves=depth=0
    for J in range(0,256,2):
        X=J*(J+1);a=[sum(v*X**i for i,v in enumerate(row)) for row in rows];a[0]+=b*I(peval(P,X)/10**76)
        if J==0:
            assert all(v.l==v.h==0 for v in a[:20]);a=divide(divide(a[20:],z[9]),z[9])
        if J==144:a=divide(divide(a,z[10]),z[10])
        if J==18:a=divide(a,I(Q(1,100)))
        if J==76:a=[-v for v in divide(a,I(1))]
        l,d=certify(a,J);leaves+=l;depth=max(depth,d)
        if J in JS:print('Contact quotient spin',J,'certified, leaves',l,'depth',d,flush=True)
    # For X>=256*257, expand in (X-X0). Higher crossing coefficients nonnegative.
    X0=256*257;ps=[sum(P[k]*comb(k,i)*X0**(k-i) for k in range(i,len(P)))/10**76 for i in range(len(P))]
    assert min(ps[3:])>=0
    for i in range(3):
        a=[sum(row[k]*comb(k,i)*X0**(k-i) for k in range(i,3)) for row in rows];a[0]+=b*I(ps[i]);l,d=certify(a,'tail'+str(i));leaves+=l;depth=max(depth,d)
    print('Global dual positivity: PASS; 128 finite spins and infinite tail;',leaves,'Bernstein leaves, max depth',depth,flush=True)

if __name__=='__main__':
    z=root_box();dual_nonneg(z)
    # Strict positivity away from the four contacts forces every optimizer
    # to be supported there. A nonsingular moment submatrix fixes its masses.
    ys=[I(Q(1,100)),I(1),z[9],z[10]]
    M=[[y**(2*n+2) for y in ys] for n in range(3)]
    M.append([peval(gs[i],y) for i,y in enumerate(ys)])
    det=I(0)
    for p in permutations(range(4)):
        term=I((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
        for i in range(4):term*=M[i][p[i]]
        det+=term
    assert det.l>0 or det.h<0
    print('Unique primal optimizer: PASS; moment minor excludes zero',flush=True)
    # At the algebraic root, all four atom masses positive, the five exact
    # moment equalities hold, and all four dual contact residuals vanish.
    # Therefore primal objective equals dual objective, establishing optimum.
    B=I(Q(1,50))+z[0]*25000+z[1]*Q(100000,6)+z[2]*12500+z[3]*200
    def decimal(n,d):
        sign='-' if n<0 else '';a=abs(n);s=str(a).zfill(d+1);return sign+s[:-d]+'.'+s[-d:]
    # round outward to 40 digits after the decimal point
    k=10**(85-40);lo=B.l//k;hi=-((-B.h)//k)
    print('Exact global primal-dual optimum: PASS')
    print('Lower =',decimal(lo,40));print('Upper =',decimal(hi,40));print('Width =',Q(hi-lo,10**40))
    print('Integer optimum =',B.l//S);assert B.l//S==B.h//S==-104626
    cert=json.loads(Path(__file__).with_name('submission').joinpath('bound.json').read_text())
    official=Q(1,50)+2*Q(cert['slope_weight'])+sum(Q(w)/(2*n+4) for n,w in enumerate(cert['moment_weights']))
    gaplo=Q(B.l,S)-official;gaphi=Q(B.h,S)-official
    assert 0<gaplo<=gaphi<Q(3,10**17)
    print('Official rational bound is below optimum by less than 3e-17: PASS')
