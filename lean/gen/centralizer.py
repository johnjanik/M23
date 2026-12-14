"""The centralizer of g1 in M23 and its orbits on heptads and on duads
(Lean file M23/Data/Centralizer.lean).

The centralizer C has order 2688.  We record

* a stabilizer chain for C, whose correctness the Lean kernel checks;
* the orbits of C on the 253 heptads and on the 253 duads.  Each orbit is a list of entries
  (mask, parent, generator): the mask is the image, under the generator with that index,
  of the mask of the entry at position `parent`, which comes earlier in the list.  The
  first entry is the root.  So the list lies in one orbit; Lean also checks that it is
  closed under the generators.

The generators are the strong generators of the chain, in the order of the Lean function
`M23.Kit.gens`.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import N, G1, code, inv, mul  # noqa: E402
from golay import BASIS, H0, act, solver  # noqa: E402
import sylow  # noqa: E402
import steiner  # noqa: E402

LEVELS = sylow.levels_of(sylow.CENT)
GENS = [g for lv in LEVELS for g in lv["own"]]
assert all(mul(g, G1) == mul(G1, g) for g in GENS)


def orbits(points):
    seen, out = set(), []
    for m in points:
        if m in seen:
            continue
        orb, idx, queue = [(m, 0, 0)], {m: 0}, [m]
        while queue:
            a = queue.pop(0)
            for k, g in enumerate(GENS):
                b = act(g, a)
                if b not in idx:
                    idx[b] = len(orb)
                    orb.append((b, idx[a], k))
                    queue.append(b)
        seen |= set(idx)
        out.append(orb)
    return out


DUADS = [(1 << i) | (1 << j) for i in range(N) for j in range(i)]
HEPTADS = sorted(orbits([H0] + steiner.LIST), key=len)
DUAD_ORBITS = sorted(orbits(DUADS), key=len)
assert [len(o) for o in HEPTADS] == [1, 28, 112, 112]
assert [len(o) for o in DUAD_ORBITS] == [8, 21, 112, 112]
assert HEPTADS[0][0][0] == H0

_solve = solver(BASIS)
ROOT_COORDS = [_solve(o[0][0]) for o in HEPTADS]


def emit(out_dir, header):
    def pair(f):
        return "(%d, %d)" % (code(f), code(inv(f)))

    def boolean(x):
        return "true" if x else "false"

    def instrs(prog):
        return "[" + ", ".join(f"({i}, {boolean(fi)}, {j}, {boolean(fj)})"
                               for i, fi, j, fj in prog) + "]"

    def tree(orb):
        return "[" + ", ".join("(%d, %d, %d)" % e for e in orb) + "]"

    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- A stabilizer chain for the centralizer of `g₁` in `M₂₃`, of order 2688. -/")
    out.append("def cenChain : List Level := [")
    rows = []
    for lv in LEVELS:
        own = "[" + ", ".join(pair(g) for g in lv["own"]) + "]"
        tab = "[" + ",\n      ".join("none" if u is None else "some " + pair(u)
                                     for u in lv["tab"]) + "]"
        rows.append(f"  {{ b := {lv['b']}\n    own := {own}\n    prog := {instrs(lv['prog'])}\n"
                    f"    tab :=\n     {tab} }}")
    out.append(",\n".join(rows) + "]\n")
    for name, orbs, what in (("cenHeptad", HEPTADS, "heptads"), ("cenDuad", DUAD_ORBITS, "duads")):
        for k, orb in enumerate(orbs):
            out.append(f"/-- An orbit of the centralizer of `g₁` on the {what}, with {len(orb)} "
                       "elements: entries\n`(mask, parent, generator)`. -/")
            out.append(f"def {name}{k} : List (Nat × Nat × Nat) :=\n  {tree(orb)}\n")
    out.append("/-- The coordinates, in the basis of the Golay code, of the roots of the four orbits\n"
               "on heptads. -/")
    out.append("def cenRootCoords : List Nat := [" + ", ".join(str(x) for x in ROOT_COORDS) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Centralizer.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    print("base", [lv["b"] for lv in LEVELS],
          "orbits", [sum(u is not None for u in lv["tab"]) for lv in LEVELS],
          "own", [len(lv["own"]) for lv in LEVELS])
    print("heptads", [len(o) for o in HEPTADS], "duads", [len(o) for o in DUAD_ORBITS])
