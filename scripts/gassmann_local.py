#!/usr/bin/env python3
"""The duad field and the heptad field at the ramified primes.

For an M23-polynomial f the fields of degree 253 defined by the duad resolvent and the heptad
resolvent (data/golay_resolvents.json) are arithmetically equivalent: every unramified prime
has the same splitting type in both, because every element of M23 has the same cycle type on
duads and on heptads.  A decomposition group at a ramified prime need not be cyclic, and then
the two actions can differ.  This script factors both resolvents over Q_p (PARI, factorpadic)
at the ramified primes of f1 and f2 and records the degrees of the local factors.

Result: at p = 3, 7 and 23 the two fields have the same local degrees; at p = 2 they differ.
For f1 the heptad field has a prime of degree 1 above 2 and the duad field has none.
"""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
res = json.loads((ROOT / "data" / "golay_resolvents.json").read_text())
CASES = (("f1", (2, 3, 23)), ("f2", (2, 7, 23)))

prog = ["default(parisize, 2000000000);"]
for name, primes in CASES:
    for kind in ("R253_heptad", "R253_duad"):
        cs = [int(c) for c in res[name][kind]]
        prog.append(f"R = Pol({list(reversed(cs))});")
        prog.append(f'if(!issquarefree(R), print("NOT SQUAREFREE"));')
        for p in primes:
            prog.append(f'print("{name} {kind} {p} ", vecsort(apply(poldegree, factorpadic(R, {p}, 40)[,1])));')
prog.append("quit")
out = subprocess.run(["gp", "-q"], input="\n".join(prog), capture_output=True, text=True, timeout=3000).stdout
assert "NOT SQUAREFREE" not in out
table = {}
for line in out.splitlines():
    if line[:2] not in ("f1", "f2"):
        continue
    name, kind, p, degs = line.split(" ", 3)
    table.setdefault(name, {}).setdefault(p, {})[kind.split("_")[1]] = json.loads(degs.rstrip("~"))
ok = True
for name, primes in CASES:
    for p in primes:
        row = table[name][str(p)]
        assert sum(row["heptad"]) == sum(row["duad"]) == 253
        same = row["heptad"] == row["duad"]
        row["same_local_degrees"] = same
        print(f"{name}, p = {p}: heptad field {row['heptad']}")
        print(f"{' ' * len(name)}  {' ' * len(str(p))}      duad field   {row['duad']}   {'same' if same else 'DIFFERENT'}")
        ok = ok and (same == (p != 2))
(ROOT / "data" / "gassmann_local.json").write_text(json.dumps(
    {"description": "Degrees of the irreducible factors over Q_p of the heptad and duad resolvents of f1 and f2 "
                    "at their ramified primes (the local degrees e*f of the primes of the two fields of degree 253).",
     "fields": table}, indent=1) + "\n")
print("the two fields differ exactly at p = 2:", ok)
sys.exit(0 if ok else 1)
