import sys
from perm23 import *
from chain import build, BASE
elems, instr, tables = build()
def pair(ref):
    n, flag = ref
    f = elems[n]
    return (code(inv(f)), code(f)) if flag else (code(f), code(inv(f)))
out = ["import M23.Kit.Code", "namespace M23.Data", "open M23.Kit", ""]
out.append(f"def c1 : Nat := {code(G1)}")
out.append(f"def c2 : Nat := {code(G2)}")
out.append(f"def c2inv : Nat := {code(inv(G2))}")
b = lambda x: "true" if x else "false"
out.append("def program : List Instr := [" + ", ".join(f"({i}, {b(fi)}, {j}, {b(fj)})" for i, fi, j, fj in instr) + "]")
lv = []
for bp, row in zip(BASE, tables):
    ent = ", ".join("none" if r is None else "some (%d, %d)" % pair(r) for r in row)
    lv.append(f"  ⟨{bp}, [{ent}]⟩")
out.append("def chain : List Level := [\n" + ",\n".join(lv) + "]")
out.append("end M23.Data")
open(sys.argv[1], "w").write("\n".join(out) + "\n")
