"""Independent exact verification of the upper bound for the fixed PC-225 model.
No SciPy, SymPy, or official task files required. Run from any directory.
"""
from fractions import Fraction as Q
from math import factorial, floor
from pathlib import Path
import json


def kernels(y, J):
    X = J*(J+1)
    D, E = [], []
    for n in range(3):
        h = 2*n+1
        D.append(y**h*(h+2*X-(h+1)*y)/200)
        E.append(y**(h-1)*(X*(X-2)+2*h*X+Q(h*(h-1),2)
                  -(h+1)*(h+2*X)*y+Q((h+1)*(h+2),2)*y*y)/20000)
    U = -8*D[0]+18*D[1]
    G = -48*D[0]+72*D[1]
    W = 112*E[0]-648*E[1]+640*E[2]
    K = 4/y**2-4*U+W/2
    # Evaluate the Legendre Taylor coefficients directly, without a
    # coefficient-array construction or reliance on the supplied checker.
    term = Q(1)
    total = Q(0)
    for j in range(19):
        total += (-1)**(18-j)*Q((19-j)*(22-j),2)*term
        term *= Q(X-j*(j+1),(j+1)**2)
    N = factorial(18)**2*(total-Q(X*X,2)+22*X-209)
    assert N.denominator == 1
    return [y*y,y**4,y**6,G,N/y**22], K


def main():
    root = Path(__file__).resolve().parent
    data = json.loads((root/'primal_certificate.json').read_text())
    moments = [Q(0)]*5
    upper = Q(1,50)
    for atom in data['atoms']:
        y, J, m = Q(atom['y']), atom['spin'], Q(atom['mass'])
        assert Q(1,100) <= y <= 1 and isinstance(J,int) and J >= 0 and J%2 == 0
        assert m > 0
        col, K = kernels(y,J)
        moments = [a+m*b for a,b in zip(moments,col)]
        upper += m*K
    assert moments[:4] == [Q(1,4),Q(1,6),Q(1,8),Q(2)]
    assert moments[4] == 0
    assert upper == Q(data['upper_bound'])
    d = json.loads((root/'submission/bound.json').read_text())
    lower = Q(1,50)+2*Q(d['slope_weight'])+sum(Q(w)/(2*n+4) for n,w in enumerate(d['moment_weights']))
    # Conditional on exact verifier acceptance of the dual certificate,
    # weak duality proves that the integer score is globally optimal.
    assert -104626 < lower <= upper < -104625
    print('Exact primal moment and positivity checks: PASS')
    print('Primal objective =',float(upper))
    print('Submitted dual objective =',float(lower))
    print('Exact gap < 1/40:',upper-lower < Q(1,40))
    assert upper-lower < Q(1,40)
    print('Optimal integer score (conditional on official dual acceptance):',floor(lower))

if __name__=='__main__':
    main()
