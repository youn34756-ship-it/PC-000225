"""Independent rational verification of the submitted lower bound.
Uses the degree-28 Bernstein basis for energy and a shifted monomial basis
for the spin tail. Does not import the official verifier or NumPy/SciPy.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm, floor
from pathlib import Path
import json


def crossing_coefficients():
    # Polynomial algebra in X, using the Taylor expansion of P_J(1+2t).
    p = [Q(1)]
    a = [Q(0)]*19
    for j in range(19):
        for i, c in enumerate(p):
            a[i] += (-1)**(18-j)*Q((19-j)*(22-j),2)*c
        if j != 18:
            z = [Q(0)]*(len(p)+1)
            for i,c in enumerate(p):
                z[i] -= c*j*(j+1)/(j+1)**2
                z[i+1] += c/(j+1)**2
            p = z
    a[0] -= 209
    a[1] += 22
    a[2] -= Q(1,2)
    return [v*factorial(18)**2 for v in a]


def energy_coefficients(lam, eta):
    # Collect coefficients directly from K=4/y^2-4U+W/2 and G.
    # rows[k][p] multiplies y^k X^p after multiplying by y^22.
    a = [[Q(0)]*3 for _ in range(29)]
    a[20][0] = Q(4)
    for n in range(3):
        a[24+2*n][0] -= lam[n]
        h = 2*n+1
        d = (-4*[-8,18,0][n]-eta*[-48,72,0][n])/200
        e = Q([112,-648,640][n],40000)
        a[22+h][0] += d*h
        a[22+h][1] += 2*d
        a[23+h][0] -= d*(h+1)
        a[21+h][0] += e*Q(h*(h-1),2)
        a[21+h][1] += e*(2*h-2)
        a[21+h][2] += e
        a[22+h][0] -= e*(h+1)*h
        a[22+h][1] -= 2*e*(h+1)
        a[23+h][0] += e*Q((h+1)*(h+2),2)
    return a


def eval_poly(a,x):
    return sum(v*x**k for k,v in enumerate(a))


def main():
    d = json.loads((Path(__file__).resolve().parent/'submission/bound.json').read_text())
    lam = list(map(Q,d['moment_weights'])); eta = Q(d['slope_weight']); beta = Q(d['null_weight'])
    edges = [Q(1,100)] + list(map(Q,d['energy_cuts'])) + [Q(1)]
    tail = d['tail_spin']; x0=tail*(tail+1)
    assert len(lam)==3 and beta >= 0 and len(edges)<=65
    assert all(a<b for a,b in zip(edges,edges[1:])) and 2<=tail<=1024 and tail%2==0
    p = crossing_coefficients(); assert p[-1]==2
    tailp = [sum(p[k]*comb(k,i)*x0**(k-i) for k in range(i,19)) for i in range(19)]
    assert all(beta*v>=0 for v in tailp[3:])
    xs = [j*(j+1) for j in range(0,tail,2)]
    ns = [eval_poly(p,x) for x in xs]
    assert all(v.denominator==1 for v in ns)
    rows = energy_coefficients(lam,eta)
    nonzero = [k for k,r in enumerate(rows) if any(r)]
    count=0
    for l,r in zip(edges,edges[1:]):
        # Bernstein coefficient i of y^k on [l,r] via binomial expansion.
        tab = {k:[sum(Q(comb(k,j)*comb(i,j),comb(28,j))*l**(k-j)*(r-l)**j
                     for j in range(min(i,k)+1)) for i in range(29)] for k in nonzero}
        for i in range(29):
            a,b,c = [sum(rows[k][n]*tab[k][i] for k in nonzero) for n in range(3)]
            scale=lcm(a.denominator,b.denominator,c.denominator,beta.denominator)
            A,B,C,D=[int(v*scale) for v in (a,b,c,beta)]
            assert all(A+B*x+C*x*x+D*int(n)>=0 for x,n in zip(xs,ns))
            assert a+b*x0+c*x0*x0+beta*tailp[0]>=0
            assert b+2*c*x0+beta*tailp[1]>=0
            assert c+beta*tailp[2]>=0
            count+=1
    lower=Q(1,50)+2*eta+sum(v/Q(2*n+4) for n,v in enumerate(lam))
    print('Independent exact dual check: PASS')
    print('Bernstein coefficient rows:',count,'finite spins per row:',len(xs),'and all higher spins')
    print('Rational lower bound =',lower)
    print('Approximation =',float(lower),'floor =',floor(lower))

if __name__=='__main__':
    main()
