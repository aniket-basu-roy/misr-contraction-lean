#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
python3 -I - "$log" <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
targets=re.findall(r'^#print axioms (\S+)',Path("Audit.lean").read_text(),re.M)
assert len(targets) == len(set(targets)) == 2033
for name in targets:
    r=re.search(r"'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    assert r is not None, name
    if r[1]:
        assert {a.strip() for a in r[1].split(',')} <= {'propext','Classical.choice','Quot.sound'}, name
print('All',len(targets),'axiom checks passed.')
PY
lake env leanchecker --verbose --fresh EndTests
echo 'Fresh kernel replay passed for EndTests and its imports.'
