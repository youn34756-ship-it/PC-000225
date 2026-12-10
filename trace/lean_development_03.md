# Third Lean development record

This is a redacted retrospective record, not the complete original
agent tool-call export.

- Run 48549163933: 29 root-certificate foundations passed. Concrete
  root checks failed at ordinary tactic reduction transparency, not
  because a false inequality was found.
- Commit dec171a778ae9cdd73b557e046406ae2135f2567 uses `decide +kernel`,
  not native_decide. Run [48549476068](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48549476068)
  completed successfully. `pc225_algebraic_root` passed the three
  standard axiom audit.
- ContactPoly and AlgebraicModel compiled in run 48549889926.
- The contact partition generator replays 182 exact Bernstein leaves
  (run 48551129232). The Python generator's trailing zero interval bug
  was corrected before this successful replay.
- Run [48551421817](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48551421817)
  compiled ContactCertificate and RootEquations, including all 13
  root equation audits and the proof of the exact physical conditions.
  It failed on the two following ContactSign proofs. Commit
  ec62295bc6dbecc77c004181c345f533c249a0ef addresses those.
- Added ExactMainCore (attainment and support), ExactUniqueness
  (nonsingular moment matrix and uniqueness), and ExactMain
  (unconditional final statements). Current parallel workflow
  [48552192584](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48552192584)
  performs kernel verification of the remaining obligations.

The final proof is not counted as complete until all target declarations
have a successful standard-axiom audit.

## Verified final components

- Run [48552192584](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48552192584)
  passed shared preparation, the concrete root recheck, and all 16
  contact blocks (128 finite spins). The initial model job failed on
  an upper-endpoint list equality, so the run was not globally green.
- Run [48553003365](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553003365)
  assembled all checked blocks and verified the three tail polynomials.
  Both finite_contact_positive and tail_contact_positive have only the
  three standard axioms.
- Run 48552789605 passed ContactSign but exposed dependent-subtype
  parity and finite-sum rewriting errors in ExactMainCore. Commit
  ba07c4349360e8f2eedfaa1c11547aba8d5a4587 fixed those.
- Run 48553184634 compiled all ExactMainCore theorems, including
  alg_global_minimum and optimal_contact_ae. ExactUniqueness failed on
  unavailable notation 'on', corrected by explicit pairwise
  disjointness in commit a697438a664d52c7a501732f7391a32b48eb315c.
- Run [48553494778](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553494778)
  completed successfully. The moment matrix is nonsingular and
  alg_optimizer_unique has only the three standard axioms.
- Run [48553835999](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48553835999)
  is the final theorem assembly, using checked artifacts from these
  exact source-matched runs. See the run for the actual final verdict.

The script verify_exact_lean.sh supports a full rebuild from source
without relying on archived CI artifacts.

## Final successful theorem audit

Run 48553835999, job 149177607477, completed successfully. Actual final
Lean reports:

```
'PC225.pc225_exact_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC225.pc225_unique_optimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC225.pc225_optimum_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound]
Exact global optimum, unique optimizer and rigorous decimal enclosure: kernel verified.
```

The final theorem source was checked at model revision 5f3f136c808c2a27fb3a9693258d9425e5c736dd. The source-only rebuild script is provided separately. One nonfatal style warning suggests theorem rather than def for exactConditions. No complete raw trajectory export is claimed.
