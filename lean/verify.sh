#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
audit=$(mktemp)
trap 'rm -f -- "$audit"' EXIT
lake env lean -j2 -s65536 Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

source = Path('Audit.lean').read_text()
output = Path(sys.argv[1]).read_text()
expected = set(re.findall(r'^#print axioms ([\w.\']+)$', source, re.M))
reports = dict(re.findall(r"^'(.*)' depends on axioms:\s*\[([^\]]*)\]", output, re.M))
reports.update((name, '') for name in re.findall(r"^'(.*)' does not depend on any axioms", output, re.M))
missing = {name for name in expected if name not in reports and f"Paper60.{name}" not in reports}
if not expected or missing:
    sys.exit(f'Missing axiom reports: {sorted(missing)}')
for name, report in reports.items():
    unexpected = {a.strip() for a in report.split(',') if a.strip()} - {'propext', 'Classical.choice', 'Quot.sound'}
    if unexpected:
        sys.exit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'Verified {len(reports)} Paper 60 axiom reports.')
PY
