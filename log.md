# Work log (retrospective summary, not a complete raw AI trajectory)

2026-12-10. Read PC-000225 task and ran its original benchmark; result A/L2,
objective -1003700. Parameter choices are exactly those of the official task.
Explored a sampled linear program with fixed crossing multiplier from
10^-81 to 10^-75; found improvement and identified the small-y negative
crossing constraint as limiting the multiplier. Joint floating LP with
scaled weights gave an approximate objective -104624.816 (not certified).
Refined the energy intervals and optimized the degree-28 Bernstein
coefficient inequalities, with an analytic shifted-power spin-tail check.
Rounded the weights to rationals and subtracted 1/10 from lambda_0 to provide
exact slack. Guard 1/100 failed; guard 1/10 passed. The final dual objective
is -104625.63676406043. The unmodified supplied checker accepted A/L3.

A primal LP restricted to branches J=0,18,76,144 gave five rational energy
points. Recomputed the masses exactly via a rational 5x5 linear system,
and independently verified positivity, all five moments, and the exact
objective -104625.61183414613 (display rounded). Both exact bounds fall
inside the same integer interval and differ by less than 1/40.
Independent standard-library dual and primal checks passed. This summary
is not a substitute for a complete exported AI trajectory.

## Exact optimum follow-up

- Re-read the supplied checker and confirmed its milestone rule has no L4 branch.
- Solved the eleven rational contact and moment equations numerically at 90-digit precision to generate a candidate center (not evidence by itself).
- Verified root existence and uniqueness within a radius-1e-48 box using exact directed-rounding interval arithmetic and a contraction proof.
- Factored the four contact polynomials using the certified equations; proved strict positivity elsewhere by rational Bernstein subdivision, including the infinite-spin tail.
- Certified an invertible four-moment matrix, hence uniqueness of the primal optimum. Primal and dual coincide exactly.
- Refined the official rational lower certificate to within 3e-17 of the optimum with nine energy segments. Original checker A/L3, independent exact dual verification, previous rational primal verification, and the new exact optimum verification all passed.
