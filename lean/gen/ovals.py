"""The graph of real points of the three real covers (Lean file M23/Data/Ovals.lean).

For a real class with triple (g1, b, c) and real structure c0, the real points above
t > 0 are A = Fix(c0) and those above t < 0 are B = Fix(c0 g1).  Vertices are pairs
(side, point).  Edges [GM, Theorem 7.2 (ii)]:

* through infinity: (A, x) -- (B, m x), where m = c^-1 or m = b according to the
  orientation convention;
* through 0, unramified: (A, x) -- (B, x) when g1 x = x;
* through 0, ramified: (s, x) -- (s, g1 x) when g1 x != x.

We record the connected components, each as a list in which consecutive vertices are
adjacent.  The Lean kernel checks the lists.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import N, G1, inv  # noqa: E402
import nielsen as ni  # noqa: E402

REAL_ROWS = [0, 1, 4]


def components(i, m):
    c0 = ni.HK[i]
    A = [x for x in range(N) if c0[x] == x]
    Bs = [x for x in range(N) if c0[G1[x]] == x]
    verts = [(0, x) for x in A] + [(1, x) for x in Bs]
    adj = {v: set() for v in verts}

    def edge(v, w):
        assert v in adj and w in adj, (v, w)
        if v != w:
            adj[v].add(w)
            adj[w].add(v)

    for x in A:
        edge((0, x), (1, m[x]))
        if G1[x] == x:
            edge((0, x), (1, x))
    for s, x in verts:
        edge((s, x), (s, G1[x]))
    assert all(len(adj[v]) in (1, 2) for v in verts), sorted(len(adj[v]) for v in verts)
    comps, seen = [], set()
    for v in verts:
        if v in seen:
            continue
        # walk from an end of the path, or anywhere on a cycle
        start = v
        comp_set, stack = {v}, [v]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in comp_set:
                    comp_set.add(w)
                    stack.append(w)
        ends = [u for u in comp_set if len(adj[u]) == 1]
        if ends:
            start = min(ends)
        path, prev, cur = [start], None, start
        while True:
            nxt = [w for w in sorted(adj[cur]) if w != prev and w not in path]
            if not nxt:
                break
            prev, cur = cur, nxt[0]
            path.append(cur)
        assert set(path) == comp_set
        seen |= comp_set
        comps.append(path)
    return comps


DATA = {}
for i in REAL_ROWS:
    DATA[(i, "c")] = components(i, inv(ni.C[i]))
    DATA[(i, "b")] = components(i, ni.B[i])


def emit(out_dir, header):
    def vert(v):
        return "(%s, %d)" % ("true" if v[0] else "false", v[1])

    out = [header, "namespace M23.Data", ""]
    for (i, conv), comps in DATA.items():
        what = "the inverse of the third entry" if conv == "c" else "the second entry"
        out.append(f"/-- The components of the graph of real points of row {i}, with the edges through\n"
                   f"infinity given by {what}. -/")
        out.append(f"def ovals{i}{conv} : List (List (Bool × Fin 23)) :=\n  ["
                   + ",\n   ".join("[" + ", ".join(vert(v) for v in comp) + "]" for comp in comps) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Ovals.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    for key, comps in DATA.items():
        print(key, "components", len(comps), "sizes", [len(c) for c in comps])
