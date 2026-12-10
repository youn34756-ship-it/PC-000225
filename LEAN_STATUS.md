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

## Exact algebraic optimum (in development)

Run [48547353011](https://github.com/youn34756-ship-it/PC-000225/actions/runs/48547353011)
successfully compiled the independent BanachCore, IntervalCore and
SlopeCore modules (22 standard-axiom reports). The final
RootCertificateCore assembly still required fixes; these have been
committed. The exact rational expression generator has passed, with
contraction upper bound displayed as 3.8231956998313246e-44 and center
correction displayed as 4.63877790901e-74. This replay is Python evidence,
not a Lean proof of the specific root.

RootMain.lean and generate_root.py implement the proposed concrete
root proof. The updated root workflow is triggered by commit
`cef0729f5baf8765825c6a9b71bff91e31ea4aba`.

Remaining:

1. Kernel-check the concrete 11-dimensional root certificate.
2. Prove its equations equal the precise moment and contact conditions.
3. Verify strict global positivity of the algebraic contact quotients,
   including all spins; prove attainment, zero primal-dual gap and
   uniqueness of the measure.
4. Audit the final unconditional exact optimum theorem.

The exact real optimum and optimizer uniqueness are currently certified
by the separate exact Python proof, not yet by Lean. No L4 official
verdict is claimed. See trace/ for redacted development evidence.
