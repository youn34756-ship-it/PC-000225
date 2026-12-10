# Supplemental Lean development evidence — 2026-12-10

This record is a redacted log of the visible execution milestones from the
repository initialization turn, not a full tool-call/session export.
The linked GitHub commits and runs are primary evidence.

1. Repository access confirmed for the newly created public PC-000225.
2. Original task checker and three independent exact Python verifiers
   were rerun locally. Their stdout is archived in the four original
   *_check.txt/check_output.txt files. Original check.py SHA-256 is in
   trace/README.md. All passed.
3. Uploaded the original result package source and certificate files.
   Git blob SHA comparisons confirmed the original bytes of the 13
   non-README files. The README adds the Lean-status note.
4. Commit dfdd9155d28b71cf8dfe879037c65a5b1783fffa started the independent
   Lean project. Run 48542258617 failed: real-valued definitions needed
   noncomputable declarations; two integral rewrites failed. No theorem
   with an error-generated sorryAx is counted as verified.
5. Commit ef227657b85d57c5635208d91e894af02bf479df fixed noncomputable
   declarations and changed the integral proof. Run 48542814409 still
   failed on function-pointwise integral rewrites.
6. Commit aa07d87bd94c120878ae72cf1255d81450e3360e normalized pointwise
   identities. Run 48543132157 completed successfully, with seven
   theorem axiom audits passed.
7. Commit 9acb0f0f36213798be7679f482d6474b5a178f12 added the independent
   polynomial and Bernstein lemmas. The combined run 48543424876
   at commit 3ddfa212189b57bc38f87de6eb03043f989e1d8f passed both jobs:
   exact Python rerun and 14 Lean theorem axiom audits.
8. Commit f14a2d7c9f36b6f46e48885b8e036db15aae2217 added the rational
   five-atom witness. Run 48543576330 was started at commit
   bc7cdc74b04b8b7768d81e116bd9dffb32f2c3a0.
   See LEAN_STATUS.md and the linked run for verified results.

Original code and certificates are reproduced as source files rather
than redistributing the gated task archive. The full algebraic root
existence, positivity and uniqueness formalization remains unfinished.

Links: https://github.com/youn34756-ship-it/PC-000225/actions
