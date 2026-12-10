"""Untrusted generator of dyadic cuts for the exact contact proof.
The generated Lean theorem checks the rational interval enclosures and
Bernstein signs itself. The original Python interval verifier remains
independent evidence, not an assumed theorem.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
import json
from verify_optimal import I,S,P,peval,bern_int,bisect

ROOT=Path(__file__).resolve().parent
def coeffs(a,b,c,d,z):
    a,b,c,d=map(Q,(a,b,c,d))
    eta=I(100)*z[3];l0=I(100000)*z[0];l1=I(100000)*z[1];l2=I(100000)*z[2]
    scale=lambda v,x:I(v)*x
    return [scale(d/10**76,z[4])]+[I(0)]*19+[
        I(4*a),I(0),I(7*c/2500),
        I(193*a/1250+193*b/625)+scale(6*a/25+12*b/25,eta),
        I(-1801*a/5000-81*b/1250-81*c/5000)+scale(-12*a/25,eta)+scale(-a,l0),
        I(-1107*a/1250-369*b/625)+scale(-27*a/25-18*b/25,eta),
        I(719*a/500+16*b/125+2*c/125)+scale(36*a/25,eta)+scale(-a,l1),
        I(-12*a/25-24*b/125), I(42*a/125)+scale(-a,l2)]

def quotient(p,r):
    return [I(peval(p[i+1:],r)) for i in range(len(p))]

def cuts_for(p,label):
    # Use the same full list length, including trailing zeros, as Lean.
    b=bern_int([v.l for v in p],Q(1,100),Q(1))
    stack=[(b,Q(1,100),Q(1),0)];leaves=[]
    while stack:
        b,l,r,depth=stack.pop()
        if min(b)>0:leaves.append((l,r));continue
        assert b[0]>0 and b[-1]>0,(label,depth,'endpoint not strictly positive')
        assert depth<32,(label,'subdivision too deep')
        left,right=bisect(b);m=(l+r)/2
        stack.extend([(right,m,r,depth+1),(left,l,m,depth+1)])
    leaves.sort()
    assert leaves[0][0]==Q(1,100) and leaves[-1][1]==1
    assert all(a[1]==b[0] for a,b in zip(leaves,leaves[1:]))
    return [x[1] for x in leaves[:-1]]

def leanQ(q):
    return f"({q.numerator}/{q.denominator} : ℚ)" if q.denominator!=1 else f"({q.numerator}:ℚ)"
def cutlist(qs):return "["+", ".join(map(leanQ,qs))+"]"

def main():
    raw=json.loads((ROOT/'root_center.json').read_text())['center']
    c=[I(Q(v)) for v in raw];z=[I.bounds(v.l-10**37,v.h+10**37) for v in c]
    allcuts=[]
    for J in range(0,256,2):
        X=J*(J+1);p=coeffs(1,X,X*X,peval(P,X),z)
        if J==0:p=quotient(quotient(p[20:],z[9]),z[9])
        if J==18:p=quotient(p,I(Q(1,100)))
        if J==76:p=[-v for v in quotient(p,I(1))]
        if J==144:p=quotient(quotient(p,z[10]),z[10])
        cuts=cuts_for(p,J);allcuts.append(cuts)
    X=256*257
    ps=[sum(P[k]*comb(k,i)*X**(k-i) for k in range(i,len(P))) for i in range(len(P))]
    assert min(ps[3:])>=0
    tails=[coeffs(1,X,X*X,ps[0],z),coeffs(0,1,2*X,ps[1],z),coeffs(0,0,1,ps[2],z)]
    tailcuts=[cuts_for(p,'tail'+str(i)) for i,p in enumerate(tails)]
    print("Exact contact replay:",sum(len(c)+1 for c in allcuts+tailcuts),"Bernstein leaves")
    # One file per block. All signs are closed computations in the kernel.
    for block in range(16):
        out=["import ContactCertificate","import RootData","import RootCertificateCore","","namespace PC225",
             "set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
        for k in range(8*block,8*(block+1)):
            J=2*k
            out+=[f"theorem contact_cert_{k} : positiveCertificate (centeredBox rootCenterQ rootRadiusQ)",
                  f"    (contactExprs {J}) {cutlist(allcuts[k])} = true := by decide +kernel",
                  f"theorem contact_pos_{k} (z : Vec 11) (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z)",
                  "    (y : ℝ) (hl : 1/100 ≤ y) (hr : y ≤ 1) :",
                  f"    0 < ContactPoly.eval (evaluateCoeffs (contactExprs {J}) z) y :=",
                  f"  positiveCertificate_sound _ _ _ contact_cert_{k} z hz y hl hr",
                  f"#print axioms contact_pos_{k}",""]
        out+=["end PC225",""]
        (ROOT/f"ContactBlock{block}.lean").write_text("\n".join(out))
    out=[f"import ContactBlock{k}" for k in range(16)]
    out+=["","namespace PC225","set_option maxRecDepth 100000","set_option maxHeartbeats 0",
          "theorem finite_contact_positive (j : Fin 128) (z : Vec 11)",
          "    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z) (y : ℝ)",
          "    (hl : 1/100 ≤ y) (hr : y ≤ 1) :",
          "    0 < ContactPoly.eval (evaluateCoeffs (contactExprs (2*j.val)) z) y := by",
          "  fin_cases j"]
    for k in range(128):out.append(f"  · exact contact_pos_{k} z hz y hl hr")
    for i in range(3):
        out += [f"theorem tail_cert_{i} : positiveCertificate (centeredBox rootCenterQ rootRadiusQ)",
                f"    (tailExprs {i}) {cutlist(tailcuts[i])} = true := by decide +kernel"]
    out += ["theorem tail_contact_positive (i : Fin 3) (z : Vec 11)",
            "    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z) (y : ℝ)",
            "    (hl : 1/100 ≤ y) (hr : y ≤ 1) :",
            "    0 < ContactPoly.eval (evaluateCoeffs (tailExprs i) z) y := by",
            "  fin_cases i"]
    for i in range(3):out.append(f"  · exact positiveCertificate_sound _ _ _ tail_cert_{i} z hz y hl hr")
    out+=["#print axioms finite_contact_positive","#print axioms tail_contact_positive","end PC225",""]
    (ROOT/'ExactContactData.lean').write_text("\n".join(out))

if __name__=='__main__':main()
