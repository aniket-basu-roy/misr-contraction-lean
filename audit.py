"""Validate explicit #print axioms output, failing on any unexpected dependency."""
from pathlib import Path
import re, sys
query, log = map(Path, sys.argv[1:3])
targets = re.findall(r'^#print axioms (\S+)',query.read_text(),re.M)
text = log.read_text()
allowed = {'propext','Classical.choice','Quot.sound'}
if not targets or len(targets) != len(set(targets)): raise SystemExit("Missing or duplicate checks")
if re.search(r'sorryAx|: error|: warning', text): raise SystemExit("Check the Lean log")
for n in targets:
    h = re.search(r"'" + re.escape(n) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
    if h is None: raise SystemExit("Missing declaration "+n)
    if h[1] and not {a.strip() for a in h[1].split(',')} <= allowed:
        raise SystemExit("Unexpected axiom in "+n)
print("Passed",len(targets),"axiom checks in",query)
