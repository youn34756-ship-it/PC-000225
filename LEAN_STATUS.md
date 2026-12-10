# Supplemental Lean project — COMPLETE

The original PC-225 checker is Python (A/L3). The independent
supplemental Lean formalization of the **exact fixed moment model**
has now passed its final unconditional theorem audit.

## Final verified statements

[Final successful run 48553835999](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553835999).
The final job 149177607477 compiled ExactMain.lean from source at the
model recheck revision `5f3f136c808c2a27fb3a9693258d9425e5c736dd`,
with matching prepared and checked Lean modules.

The actual audit reported:

```
'PC225.pc225_exact_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC225.pc225_unique_optimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC225.pc225_optimum_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound]
Exact global optimum, unique optimizer and rigorous decimal enclosure: kernel verified.
```

- `pc225_exact_optimum`: the infimum over all feasible positive
  measures equals the exact algebraic dual objective and is attained
  by the explicit four-atom feasible measure.
- `pc225_unique_optimizer`: every feasible measure attaining the
  infimum equals that four-atom measure.
- `pc225_optimum_enclosure`: the exact optimal value lies in the
  closed interval [-104625.6118372028664490805067342394157732246295,
  -104625.6118372028664490805067342394157732246294].

The primal-dual gap is exactly zero, not a floating-point residual.
The interval width is 10^-40.

## Verification evidence

- [54-theorem rational bound and integer optimum](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48546630954).
- [Concrete eleven-variable algebraic root](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48549476068).
- [All 16 blocks and root recheck](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48552192584)
  (the original model job failed; all 16 contact blocks, preparation
  and root job succeeded).
- [All-spin contact assembly and three infinite-tail polynomials](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553003365).
- [Corrected model, attainment and unique optimizer](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553494778).
- [Final three unconditional theorem audits](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553835999).

## Reproduction and scope

Lean 4.35.0 and Mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned.
After installing Lean and fetching Mathlib, run
`bash verify_exact_lean.sh` in the repository root for a complete
source-only rebuild. The deterministic generators produce untrusted
data, all of whose necessary identities and signs are checked by
Lean's kernel. This script has been added for reproducibility; the
successful final CI used the source-matched checked artifacts instead
of rerunning all long computations in a single job.

No custom axioms, admitted proofs or native-code-trust shortcuts
are used by the final theorems. One nonfatal style warning in
ExactMain.lean suggests theorem rather than def for exactConditions.

The official checker remains A/L3 because its milestone logic does
not award L4. This solves the specified relaxed tree-level finite
moment model, not the full gravitational amplitude problem, and
does not establish a UV-complete physical amplitude realizing the
measure. No independent peer review or organizer approval is claimed.
The trace directory contains redacted development records and linked
CI evidence, not a complete raw tool-call export.
