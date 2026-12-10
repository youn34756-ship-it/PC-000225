# Supplemental Lean project status

The original PC-225 checker is Python (A/L3). This repository adds
independent Lean verification.

## Completed: rational bound and globally optimal integer score

Run [48546630954](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48546630954)
completed with both Lean and Python jobs successful, at commit
`0190069ee6e6474b91c7461f4dbd852cdd48ce6a`.

**54 audited named theorems** (39 core + 9 segment + 2 dual + 4 main)
depend only on propext, Classical.choice and Quot.sound. The fully
assembled theorem `PC225.pc225_integer_optimum` proves
`-104626 ≤ optimum ∧ optimum < -104625`.
The measure domain is the full closed energy interval and all
nonnegative even spins; arbitrary positive feasible measures are
allowed, not just atomic measures. The exact rational dual and five-atom
primal witnesses are fully verified.

Reproduce by running the workflow in .github/workflows/lean.yml.
The generator generate_bernstein.py is untrusted: all generated
polynomial identities and inequalities are proved by the Lean kernel.

## Exact algebraic optimum: verified root and equation correspondence

Run [48549476068](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48549476068)
completed successfully. The 29 root-certificate foundation reports and
the concrete theorem `PC225.pc225_algebraic_root` depend only on
propext, Classical.choice and Quot.sound. The unique root in the
specified radius-10^-48 ball is proved by the Lean kernel, using
rational interval bounds and ordinary kernel reduction, not native_decide.

Run [48551421817](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48551421817)
successfully compiled the contact polynomial calculus, exact model
coefficient identities, interval Bernstein soundness, and all 13
RootEquations theorems. In particular `root_contact_conditions`
proves the physical contact conditions, stationary conditions,
positive masses and five moment constraints for the root. This run
then failed on two subsequent ContactSign proofs, since corrected.

The exact contact generator independently reproduces 182 Bernstein
leaves. Its output is untrusted until Lean checks the corresponding
strict inequalities. ExactMainCore, ExactUniqueness and ExactMain are
written; their final kernel audit is still required.

Current parallel verification: [48552192584](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48552192584).
The final expected declarations are `PC225.pc225_exact_optimum`,
`PC225.pc225_unique_optimizer`, and `PC225.pc225_optimum_enclosure`.
No complete exact optimum Lean verdict is claimed before that audit.
The official Python checker remains A/L3; the supplemental Lean proof
does not change the official checker's milestone logic.
