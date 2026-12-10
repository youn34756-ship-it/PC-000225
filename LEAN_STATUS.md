# Supplemental Lean project status

This is a new independent Lean formalization, not the original official
Python checker. No official Lean theorem was supplied in the task.

## Verified

Run [48543132157](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48543132157)
completed successfully at commit `aa07d87bd94c120878ae72cf1255d81450e3360e`.
All seven Core theorems compiled, each depending only on
`propext`, `Classical.choice`, `Quot.sound`:

- cleared_eq
- residual_nonneg
- moment_weak_duality
- moment_attainment
- certified_beta_nonneg
- certified_bound_exact
- certified_score_interval

The independent exact Python proof was also rerun successfully in the
Python job of [48543424876](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48543424876).
The six principal files matched the original Git blob hashes; the
rational certificates and algebraic optimum checks all passed.

Run [48543424876](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48543424876) also completed successfully, including both Python and Lean jobs. Seven additional PolynomialCore theorems passed with the same three standard axioms: crossing_expansion, energy_expansion, bernstein_nonneg, crossing_tail_expansion, tailHigh_nonneg, spin_tail_nonneg, high_spin_X.

## Submitted for additional Lean compilation

- PrimalCore.lean: concrete five-atom rational primal witness, exact
  moments, positive masses and objective.
- [Latest combined run 48543576330](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48543576330).

These additional modules have been authored and CI requested; do not
interpret an uncompleted run as a verified theorem.

## Remaining obligations

1. Prove and verify the concrete rational Bernstein coefficient tables
   and their exact relation to the kernel definitions, including every
   finite spin and the unbounded spin tail.
2. Connect the explicit finite atomic witness to the full
   measure-theoretic feasible set.
3. Prove existence of the isolated algebraic root and its contact
   identities with the full contraction certificate.
4. Formalize strict global positivity of the algebraic contact
   quotients and uniqueness of the optimal measure.
5. Assemble and audit the unconditional exact global optimum theorem.

Only the three standard Lean axioms (or a subset) are permitted. No custom
axioms, admitted proofs or native-code-trust shortcuts count as completion.
The official A/L3 checker and the independent exact Python result remain
separate from the incomplete Lean formalization.
