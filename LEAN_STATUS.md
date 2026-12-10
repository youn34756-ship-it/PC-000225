# Supplemental Lean project

This is a **new independent formalization**, not the original official
Python checker. No official Lean theorem was supplied in the task.

Initial file `Core.lean` defines the exact moment kernels, the cleared dual
residual, the rational certificate weights, general weak duality and
complementary slackness lemmas. It includes axiom audits. These are
intermediate theorems: they do not assume or claim the concrete
pointwise certificate, the algebraic root or the complete exact optimum.
Initial compilation has been requested; consult Actions for actual results.

Remaining obligations:

1. Prove the degree-28 energy and degree-18 spin coefficient identities
   from the kernel definitions, and formally verify the concrete rational
   Bernstein certificate, including the unbounded spin tail.
2. Formalize the exact feasible atomic measures.
3. Prove the existence of the isolated algebraic root and its contact
   identities with the full contraction certificate.
4. Formalize strict global positivity of its contact quotients and the
   uniqueness of the optimal measure.
5. Assemble the exact global optimum theorem without unproved assumptions,
   and check its dependencies. Only propext, Classical.choice and
   Quot.sound are allowed (or a subset).

No custom axioms, admitted proofs or native-code-trust shortcuts will count
as completion. The original A/L3 checker and the independent Python
interval-arithmetic certificate are reported separately.
