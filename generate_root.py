"""Generate untrusted Lean data for the eleven-variable algebraic root.
The expression DAG comes from the archived F, not a different system.
The generated data will require kernel verification of its interval
bounds and equality to the model's moment/contact equations.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
from verify_optimal import F, I, AD, S, NVAR, jac, inverse

class Expr:
    def __init__(self,k,args): self.k=k;self.args=args
    @staticmethod
    def co(x): return x if isinstance(x,Expr) else Expr("lit",(Q(x),))
    @staticmethod
    def var(i): return Expr("var",(i,))
    def islit(self): return self.k=="lit"
    def __add__(a,b):
        b=Expr.co(b)
        if a.islit() and b.islit(): return Expr.co(a.args[0]+b.args[0])
        if a.islit() and a.args[0]==0:return b
        if b.islit() and b.args[0]==0:return a
        return Expr("add",(a,b))
    __radd__=__add__
    def __neg__(a):
        if a.islit():return Expr.co(-a.args[0])
        return Expr("neg",(a,))
    def __sub__(a,b):return a+-Expr.co(b)
    def __rsub__(a,b):return Expr.co(b)+-a
    def __mul__(a,b):
        b=Expr.co(b)
        if a.islit() and b.islit(): return Expr.co(a.args[0]*b.args[0])
        if a.islit():
            if a.args[0]==0:return a
            if a.args[0]==1:return b
        if b.islit():
            if b.args[0]==0:return b
            if b.args[0]==1:return a
        return Expr("mul",(a,b))
    __rmul__=__mul__
    def inv(a):
        if a.islit():return Expr.co(1/a.args[0])
        return Expr("inv",(a,))
    def __truediv__(a,b):return a*Expr.co(b).inv()
    def __rtruediv__(a,b):return Expr.co(b)*a.inv()
    def __pow__(a,n):
        if n<0:return a.inv()**(-n)
        if n==0:return Expr.co(1)
        if n==1:return a
        if a.islit():return Expr.co(a.args[0]**n)
        return Expr("pow",(a,n))
    def lean(a):
        if a.k=="lit": return f"(RExpr.lit {rat(a.args[0])})"
        if a.k=="var": return f"(RExpr.var {a.args[0]})"
        if a.k=="pow": return f"(RExpr.pow {a.args[0].lean()} {a.args[1]})"
        return "(RExpr."+a.k+" "+" ".join(x.lean() for x in a.args)+")"
    def evaluate(a,z):
        if a.k=="lit": return AD(a.args[0])
        if a.k=="var": return z[a.args[0]]
        if a.k=="neg":return -a.args[0].evaluate(z)
        if a.k=="inv":
            v=a.args[0].evaluate(z)
            assert v.v.l>0, 'nonpositive inverse denominator'
            return v.inv()
        if a.k=="pow":
            v=a.args[0].evaluate(z);p=AD(1)
            for _ in range(a.args[1]):p=v*p
            return p
        v,w=(x.evaluate(z) for x in a.args)
        if a.k=="add":return v+w
        if a.k=="mul":return v*w
        raise ValueError(a.k)

def rat(v):
    q=Q(v)
    if q.denominator==1:return f"({q.numerator} : ℚ)"
    return f"(({q.numerator} : ℚ) / {q.denominator})"
def vec(v):return "!["+",\n  ".join(rat(x) for x in v)+"]"
def mat(m):return "!["+",\n  ".join(vec(v) for v in m)+"]"
def main():
    root=Path(__file__).resolve().parent
    raw=json.loads((root/'root_center.json').read_text())['center']
    c=list(map(Q,raw));cI=list(map(I,c))
    assert all(v.l==v.h for v in cI)
    rad=Q(1,10**48)
    box=[I.bounds(v.l-10**37,v.h+10**37) for v in cI]
    A0=inverse([[v.mid() for v in row] for row in jac(cI)])
    A=[[Q(round(v*S),S) for v in row] for row in A0]
    AInv=inverse(A)
    for i in range(NVAR):
        for j in range(NVAR):
            assert sum(AInv[i][k]*A[k][j] for k in range(NVAR))==Q(i==j)
    es=[Expr.co(x) for x in F([Expr.var(i) for i in range(NVAR)])]
    assert len(es)==11
    def adinputs(B):
        return [AD(v,[I(int(i==j)) for j in range(NVAR)]) for i,v in enumerate(B)]
    vb=[e.evaluate(adinputs(box)) for e in es]
    vc=[e.evaluate(adinputs(cI)).v for e in es]
    contraction=max(sum((I(int(i==j))-sum(I(A[i][k])*vb[k].d[j] for k in range(NVAR))).norm()
                        for j in range(NVAR)) for i in range(NVAR))
    correction=max(sum(I(A[i][k])*vc[k] for k in range(NVAR)).norm() for i in range(NVAR))
    assert Q(contraction,S)<Q(1,2)
    assert Q(correction,S)<rad/2
    print('Expression replay: contraction upper',float(Q(contraction,S)),
          'center correction upper',float(Q(correction,S)))
    out=["import SlopeCore","","namespace PC225","noncomputable section",
         "set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
    for i,e in enumerate(es):out.append(f"def rootExpr{i} : RExpr 11 :=\n  {e.lean()}\n")
    out+=["def rootExpr : Fin 11 → RExpr 11 := !["+", ".join(f"rootExpr{i}" for i in range(11))+"]",
          "def rootF (z : Vec 11) : Vec 11 := fun i => (rootExpr i).eval z",
          "def rootCenterQ : Fin 11 → ℚ := "+vec(c),
          "def rootCenter : Vec 11 := fun i => (rootCenterQ i : ℝ)",
          "def rootRadiusQ : ℚ := 1/10^48",
          "def rootRadius : ℝ := (rootRadiusQ : ℝ)",
          "def rootBox (i : Fin 11) : QInterval := ⟨rootCenterQ i-rootRadiusQ, rootCenterQ i+rootRadiusQ⟩",
          "def rootCenterBox (i : Fin 11) : QInterval := ⟨rootCenterQ i,rootCenterQ i⟩",
          "def rootA : Fin 11 → Fin 11 → ℚ := "+mat(A),
          "def rootAInv : Fin 11 → Fin 11 → ℚ := "+mat(AInv),
          "end","end PC225",""]
    (root/'RootData.lean').write_text("\n".join(out))
    print('Generated RootData.lean', (root/'RootData.lean').stat().st_size,'bytes')
if __name__=='__main__': main()
