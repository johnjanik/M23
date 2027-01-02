"""Summarize Inventory.lean output. Run from the checkout root."""
import csv
from collections import Counter
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
log = Path(sys.argv[1]).read_text().splitlines()
dst = Path(sys.argv[2])
dst.mkdir(parents=True,exist_ok=True)
root = Path("lean")
audit_modules = ("M23.Audit", "M23.Geometric.CompatibilityAudit", "M23.Wewers.Audit",
                 "M23.Monodromy.Audit", "M23.Monodromy.InfinityAudit",
                 "M23.Monodromy.IntegralAudit", "M23.Monodromy.GlobalAudit")
guard_source = "\n".join((root / (m.replace(".", "/") + ".lean")).read_text() for m in audit_modules)
guards = set(re.findall(r"^#print axioms (.+)$", guard_source, re.M))
assert len(guards)==guard_source.count("#guard_msgs in")
ax = [line.split("\t")[1:] for line in log if line.startswith("M23AX\t")]
header, *rows = [line.split("\t")[1:] for line in log if line.startswith("M23AUDIT\t")]
assert not any("error:" in line for line in log)
assert len(ax)==len({r[2] for r in ax})
assert guards <= {r[2] for r in ax}
assert {r[2] for r in rows} == {r[2] for r in ax if r[1]=="theorem"}
assert all(r[5]!="error" for r in rows)
mods={m for m,k,n,a in ax}
sources = list(root.glob("*.lean"))+[p for sub in ("M23","M23Native") for p in (root/sub).rglob("*.lean")]
empty = {'.'.join(p.relative_to(root).with_suffix('').parts) for p in sources} - mods
assert empty == {"M23", "M23Native", *audit_modules}
print("Lean files", len(sources), "modules with declarations", len(mods))
print("Declarations",len(ax),dict(sorted(Counter(r[1] for r in ax).items())))
print("Direct guards",len(guards),dict(Counter(r[1] for r in ax if r[2] in guards)))
native={n for m,k,n,a in ax if k=="axiom"}
std={"propext","Classical.choice","Quot.sound"}
expected_native = {
    f"Mathieu.{n}._native.native_decide.ax_1_1" for n in
    ("census_eq", "cen_eq", "ncensus_eq", "vcensus_eq", "vcensus_eq_r", "LocalTails.tensor_check")
}
# Only the four-tail Boolean check may use compiled evaluation in
# this proof. Pin every dependent, including the generated axiom itself.
tail = "Mathieu.LocalTails.Tail."
moment = tail + "checked_moments._native.native_decide.ax_1_1"
expected_native.add(moment)
moment_users = {
    ("M23.Monodromy." + m, "theorem", tail + name)
    for m, names in {
        "Evaluation": ("checked_moments", "checked"),
        "Infinity": ("labelled_inertia",),
        "IntegralResult": ("special_models",),
        "GlobalResult": ("global_models",),
        "Result": ("five_preserved", "generic_order", "lifted_action",
                   "lifted_involution", "two_tail_actions"),
    }.items() for name in names
}
assert {name for _, _, name in moment_users} <= guards
moment_users.add(("M23.Monodromy.Evaluation", "axiom", moment))
found = {(m, k, n) for m, k, n, a in ax if moment in a.split(",")}
assert found == moment_users, found.symmetric_difference(moment_users)
assert native == expected_native, native.symmetric_difference(expected_native)
allused={a for r in ax for a in r[-1].split(",") if a}
assert allused==native | std, allused-std-native
for name in ("Geometric", "Wewers"):
    group = [r for r in ax if r[0].startswith(f"M23.{name}.")]
    assert group and all(set(filter(None, r[-1].split(","))) <= std for r in group)
    print(name, "declarations", len(group), "theorems", sum(r[1] == "theorem" for r in group),
          "directly guarded", sum(r[2] in guards for r in group))
monodromy = [r for r in ax if r[0].startswith("M23.Monodromy.") or
             r[0] == "M23Native.MarkedMoments"]
assert monodromy and all(set(filter(None, r[-1].split(","))) <= std | {moment}
                         for r in monodromy)
print("Monodromy including evaluator declarations", len(monodromy),
      "theorems", sum(r[1] == "theorem" for r in monodromy),
      "directly guarded", sum(r[2] in guards for r in monodromy))
print("Standard dependencies",sorted(std))
for dep in sorted(native):
    print(dep,"theorem dependents including the origin",sum(dep in r[-1].split(",") for r in rows))
def native_dep(r):
    return int(bool(native.intersection(r[-1].split(","))))
print("Native-dependent theorem entries",sum(map(native_dep,rows)),
      "directly guarded",sum(native_dep(r) for r in rows if r[2] in guards))
src={}
def origin(m,l):
    if l=="0": return "no-range"
    if m not in src: src[m]=(root/(m.replace(".","/")+".lean")).read_text().splitlines()
    line=src[m][int(l)-1]
    return "theorem-line" if re.search(r"\b(theorem|lemma)\b",line) else "other-line"
print("Telescope results",dict(sorted(Counter(r[5] for r in rows).items())))
print("Source classification",dict(Counter(origin(r[0],r[1]) for r in rows)))
print("Candidates")
for r in rows:
    if r[5].startswith("candidate"):print(*r[:3])
def write(path,head,records):
    with (dst/path).open('w',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(head)
        for r in records:w.writerow(r)
write("theorems.tsv",header+["guarded","native","origin"],
      (r+[int(r[2] in guards),native_dep(r),origin(r[0],r[1])]
       for r in sorted(rows,key=lambda t:(t[0],int(t[1]),t[2]))))
write("declarations.tsv",["module","kind","name","axioms","guarded","native"],
      (r+[int(r[2] in guards),native_dep(r)] for r in sorted(ax)))
(dst/"candidates.txt").write_text("\n".join(line for line in log if not line.startswith("M23"))+"\n")

# A contradiction found in an outer telescope requires human inspection.
# Only the following generated impossible branches were reviewed at 712d2ca.
reviewed = {
    "M23.Kit.testBit_packBits._proof_1_5",
    "Mathieu.steiner._proof_1_1",
    "Mathieu.LocalTails.Relation.reduceTerm._proof_1_4",
    "Mathieu.LocalTails.layer_degree._proof_1_1",
    "Mathieu.steiner_of_perfect._proof_1_1",
    "Mathieu.indexOf_eq_iff._proof_1_4",
    "Mathieu.conj_rep_of_cycleType._proof_1_9",
}
unexpected = {r[2] for r in rows if r[5].startswith("candidate")} - reviewed
assert not unexpected, f"Review new contradiction candidates: {sorted(unexpected)}"
