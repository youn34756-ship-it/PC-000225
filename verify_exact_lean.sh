#!/usr/bin/env bash
# Rebuild every exact-optimum Lean module from the archived source and
# deterministic certificate generators. No CI artifacts are required.
# Run in the repository root after installing pinned Lean and Mathlib.
set -euo pipefail
mkdir -p .lake/build/lib/lean lean-logs
python3 generate_root.py
python3 generate_contacts.py
compile() {
  lake env lean -o ".lake/build/lib/lean/$1.olean" "$1.lean" 2>&1 | tee "lean-logs/$1.log"
}
for m in Core PolynomialCore PrimalCore ModelCore CertificateCore BanachCore IntervalCore SlopeCore RootCertificateCore ContactPoly AlgebraicModel ContactCertificate RootData RootEquations ContactSign ExactMainCore ExactUniqueness RootMain; do
  compile "$m"
done
for n in $(seq 0 15); do
  compile "ContactBlock$n"
done
compile ExactContactData
compile ExactMain
python3 - <<'PY'
import re
from pathlib import Path
s = Path('lean-logs/ExactMain.log').read_text()
reports = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", s)
expected = {'PC225.pc225_exact_optimum','PC225.pc225_unique_optimizer','PC225.pc225_optimum_enclosure'}
assert {n for n,_ in reports} == expected, reports
for n,r in reports:
    assert set(x.strip() for x in r.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}, (n,r)
print('Exact global optimum, unique optimizer and rigorous decimal enclosure: kernel verified.')
PY
