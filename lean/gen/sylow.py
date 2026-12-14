"""A Sylow 2-subgroup of M23 and the involutions in it (Lean file M23/Data/Sylow.lean).

The centralizer of g1 has order 2688 = 2^7 * 21, so it contains a Sylow 2-subgroup P of
M23, of order 128.  We record

* a stabilizer chain for P, whose correctness the Lean kernel checks;
* for each involution t of P an element h of M23 with h g1 h^-1 = t.

By Sylow's theorem every involution of M23 is conjugate to one in P, hence to g1.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import ID, N, G1, G2, code, conj, inv, mul  # noqa: E402


def closure(gens):
    seen = {ID}
    queue = [ID]
    while queue:
        x = queue.pop()
        for g in gens:
            y = mul(g, x)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def conjugates():
    """Every conjugate x of g1 in M23, with an element h such that h g1 h^-1 = x."""
    seen = {G1: ID}
    queue = [G1]
    while queue:
        x = queue.pop(0)
        for g in (G1, G2):
            y = conj(g, x)
            if y not in seen:
                seen[y] = mul(g, seen[x])
                queue.append(y)
    return seen


CONJ = conjugates()
assert len(CONJ) == 3795


def centralizer():
    gens = []
    group = {ID}
    for x, h in CONJ.items():
        for g in (G1, G2):
            s = mul(inv(CONJ[conj(g, x)]), mul(g, h))
            assert conj(s, G1) == G1
            if s not in group:
                gens.append(s)
                group = closure(gens)
                if len(group) == 2688:
                    return group
    raise AssertionError


CENT = centralizer()


def sylow():
    """A subgroup of order 128 of the centralizer, built by index 2 steps."""
    K = {ID, G1}
    cand = sorted(CENT)
    while len(K) < 128:
        for x in cand:
            if x in K or mul(x, x) not in K:
                continue
            xi = inv(x)
            if all(mul(mul(x, k), xi) in K for k in K):
                K = K | {mul(x, k) for k in K}
                break
        else:
            raise AssertionError
    assert closure(sorted(K)) == K
    return K


P = sylow()
assert len(P) == 128


def levels_of(group):
    """A stabilizer chain for a small group given by the set of its elements."""
    base, stabs = [], [set(group)]
    while len(stabs[-1]) > 1:
        cur = stabs[-1]
        b = next(p for p in range(N) if any(x[p] != p for x in cur))
        base.append(b)
        stabs.append({x for x in cur if x[b] == b})
    # strong generators, from the last level up
    owns = [[] for _ in base]
    for i in reversed(range(len(base))):
        later = [g for own in owns[i + 1:] for g in own]
        K = closure(later) if later else {ID}
        assert K == stabs[i + 1]
        for x in sorted(stabs[i]):
            if x not in K:
                owns[i].append(x)
                K = closure(owns[i] + later)
        assert K == stabs[i]
    # transversals as Schreier trees, exactly as in chain.build
    levels = []
    for i, b in enumerate(base):
        gens = [g for own in owns[i:] for g in own]
        size = 1 + len(gens)
        t = {b: (ID, 0)}
        prog, queue = [], [b]
        while queue:
            pt = queue.pop(0)
            for k, s in enumerate(gens):
                q = s[pt]
                if q in t:
                    continue
                u, idx = t[pt]
                if idx == 0:
                    t[q] = (s, 1 + k)
                else:
                    prog.append((1 + k, False, idx, False))
                    t[q] = (mul(s, u), size)
                    size += 1
                queue.append(q)
        levels.append({"b": b, "own": owns[i], "prog": prog,
                       "tab": [t[p][0] if p in t else None for p in range(N)]})
    order = 1
    for lv in levels:
        order *= sum(u is not None for u in lv["tab"])
    assert order == len(group)
    return levels


LEVELS = levels_of(P)
INVOLUTIONS = sorted(x for x in P if x != ID and mul(x, x) == ID)
assert all(x in CONJ for x in INVOLUTIONS)
CONJUGATORS = [CONJ[x] for x in INVOLUTIONS]


def emit(out_dir, header):
    def pair(f):
        return "(%d, %d)" % (code(f), code(inv(f)))

    def boolean(x):
        return "true" if x else "false"

    def instrs(prog):
        return "[" + ", ".join(f"({i}, {boolean(fi)}, {j}, {boolean(fj)})"
                               for i, fi, j, fj in prog) + "]"

    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- A stabilizer chain for a subgroup of order 128 of `M₂₃`, contained in the\n"
               "centralizer of `g₁`. -/")
    out.append("def sylChain : List Level := [")
    rows = []
    for lv in LEVELS:
        own = "[" + ", ".join(pair(g) for g in lv["own"]) + "]"
        tab = "[" + ",\n      ".join("none" if u is None else "some " + pair(u)
                                     for u in lv["tab"]) + "]"
        rows.append(f"  {{ b := {lv['b']}\n    own := {own}\n    prog := {instrs(lv['prog'])}\n"
                    f"    tab :=\n     {tab} }}")
    out.append(",\n".join(rows) + "]\n")
    out.append("/-- Elements `h` of `M₂₃`: the conjugates `h g₁ h⁻¹` are the involutions of the\n"
               "subgroup of order 128. -/")
    out.append("def sylConj : List Pair :=\n  [" + ",\n   ".join(pair(h) for h in CONJUGATORS) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Sylow.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    print("base", [lv["b"] for lv in LEVELS],
          "orbits", [sum(u is not None for u in lv["tab"]) for lv in LEVELS],
          "own", [len(lv["own"]) for lv in LEVELS],
          "involutions", len(INVOLUTIONS))
