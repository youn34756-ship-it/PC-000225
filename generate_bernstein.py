"""Generate Lean proofs of the exact rational dual certificate.
Untrusted code generator: all identities and row inequalities are checked
by the Lean kernel. Uses only the archived rational data.
"""
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import json
from verify_dual import energy_coefficients

ROOT=Path(__file__).resolve().parent
d=json.loads((ROOT/'submission/bound.json').read_text())
weights=list(map(Q,d['moment_weights']))
eta=Q(d['slope_weight'])
beta=Q(d['null_weight'])
edges=[Q(1,100)]+list(map(Q,d['energy_cuts']))+[Q(1)]
rows=energy_coefficients(weights,eta)
def real(x):
    x=Q(x)
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"(({x.numerator} : ℝ) / {x.denominator})"
def make(n,l,r):
    # Unnormalised Bernstein coefficients of the energy polynomials:
    # each term is coefficient_i * t^i * (1-t)^(28-i).
    tab = [[sum(Q(comb(k,j)*comb(i,j)*comb(28,i),comb(28,j))*
             l**(k-j)*(r-l)**j for j in range(min(i,k)+1))
             for i in range(29)] for k in range(29)]
    a = [[sum(rows[k][p]*tab[k][i] for k in range(29))
          for i in range(29)] for p in range(3)]
    a.append([beta*comb(28,i) for i in range(29)])
    D=lcm(*(q.denominator for ar in a for q in ar))
    a=[[int(q*D) for q in ar] for ar in a]
    name=f"Seg{n}"
    s=["import CertificateCore","","namespace PC225",f"namespace {name}",
       "noncomputable section","set_option maxRecDepth 100000",
       "set_option maxHeartbeats 0",""]
    for v,ar in zip("abcd",a):
        s.append(f"def {v} : Fin 29 → ℤ := !["+",\n  ".join(map(str,ar))+"]")
    s.extend(["",f"def scale : ℝ := {D}",""])
    for v,p in zip("abcd",["energyA certifiedWeights","energyB certifiedWeights","energyC",""]):
        expr=f"{p} ({real(l)}+({real(r)}-{real(l)})*t)" if p else "certifiedWeights.beta"
        s.extend([f"theorem identity_{v} (t : ℝ) :",
            f"    scale * {expr} = rawBernstein (fun i => ({v} i : ℝ)) t := by",
            f"  norm_num [scale, {v}, rawBernstein, Fin.sum_univ_succ, energyA, energyB, energyC, certifiedWeights]",
            "  <;> ring",""])
    # One closed proposition per row; ordinary decide, never native_decide.
    for i in range(29):
        aa,bb,cc,dd=(ar[i] for ar in a)
        s.extend([f"theorem finite_{i} : finiteRowOK ({aa}) ({bb}) ({cc}) ({dd}) := by decide",
                  f"theorem tail_{i} : tailRowOK ({aa}) ({bb}) ({cc}) ({dd}) := by decide"])
    s.extend(["","theorem finite_all (i : Fin 29) : finiteRowOK (a i) (b i) (c i) (d i) := by",
              "  fin_cases i"])
    for i in range(29):
        s.append(f"  · exact finite_{i}")
    s.extend(["","theorem tail_all (i : Fin 29) : tailRowOK (a i) (b i) (c i) (d i) := by",
              "  fin_cases i"])
    for i in range(29):
        s.append(f"  · exact tail_{i}")
    s.extend(["",f"theorem verified (y : ℝ) (hl : {real(l)} ≤ y) (hr : y ≤ {real(r)})",
              "    (hy : y ≠ 0) (J : ℕ) (he : Even J) :",
              "    0 ≤ clearedResidual certifiedWeights y ((J : ℝ)*((J : ℝ)+1)) := by",
              f"  exact segment_nonneg a b c d scale {real(l)} {real(r)} y",
              "    (by norm_num [scale]) (by norm_num) hl hr hy",
              "    identity_a identity_b identity_c identity_d finite_all tail_all J he","",
              "#print axioms verified","end",f"end {name}","end PC225",""])
    (ROOT/(name+".lean")).write_text("\n".join(s))
    print(name, "digits scale",len(str(D)), "bytes",len("\n".join(s)))
for n,(l,r) in enumerate(zip(edges,edges[1:])):
    make(n,l,r)
s=[f"import Seg{n}" for n in range(len(edges)-1)]
s+=["","namespace PC225","noncomputable section",
    "theorem certified_cleared_all (y : ℝ) (hl : 1/100 ≤ y) (hr : y ≤ 1)",
    "    (J : ℕ) (he : Even J) :",
    "    0 ≤ clearedResidual certifiedWeights y ((J : ℝ)*((J : ℝ)+1)) := by",
    "  have hy : y ≠ 0 := by linarith"]
for n,r in enumerate(edges[1:-1]):
    indent="  "+"  "*n
    s+= [indent+f"by_cases h{n} : y ≤ {real(r)}",
         indent+f"· exact Seg{n}.verified y "+("hl" if n==0 else f"(le_of_lt (lt_of_not_ge h{n-1}))")+f" h{n} hy J he",
         indent+"·"]
    # Put next by_cases on same line as the dot (avoids indentation ambiguity).
# Reformat nested bullet lines.
s2=[]
for line in s:
    if s2 and s2[-1].strip()=="·":
        s2[-1]=s2[-1]+" "+line.lstrip()
    else:
        s2.append(line)
n=len(edges)-2
s2[-1]+=f" exact Seg{n}.verified y (le_of_lt (lt_of_not_ge h{n-1})) hr hy J he"
s2+=["","theorem certified_residual_all (y : ℝ) (hl : 1/100 ≤ y) (hr : y ≤ 1)",
     "    (J : ℕ) (he : Even J) :",
     "    0 ≤ residual certifiedWeights y ((J : ℝ)*((J : ℝ)+1)) := by",
     "  exact residual_nonneg _ _ _ (by linarith) (certified_cleared_all y hl hr J he)",
     "#print axioms certified_cleared_all",
     "#print axioms certified_residual_all","end","end PC225",""]
(ROOT/'RationalDual.lean').write_text("\n".join(s2))
