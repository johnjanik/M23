"""A stabilizer chain for <g1, g2> in which every element is a recorded product.

Every permutation used is an entry of a straight-line program: entry n is the
product of two earlier entries, each possibly inverted.  The Lean side replays
the program, so membership of every transversal element in <g1, g2> is checked
there and nothing computed here is trusted.
"""
from perm23 import ID, N, G1, G2, inv, mul

ORDER = 10_200_960
BASE = [0, 1, 2, 3, 4, 5]


class Program:
    def __init__(self, gens):
        self.elems = [ID] + list(gens)          # entry 0 is the identity
        self.instr = []                         # (i, inverted?, j, inverted?)
        self.memo = {}

    def perm(self, ref):
        i, flag = ref
        return inv(self.elems[i]) if flag else self.elems[i]

    def mul(self, a, b):
        if a[0] == 0:
            return b
        if b[0] == 0:
            return a
        key = (a, b)
        if key not in self.memo:
            self.instr.append((a[0], a[1], b[0], b[1]))
            self.elems.append(mul(self.perm(a), self.perm(b)))
            self.memo[key] = (len(self.elems) - 1, False)
        return self.memo[key]

    @staticmethod
    def inverse(a):
        return (a[0], not a[1]) if a[0] else a


def build():
    P = Program([G1, G2])
    ngen = 3
    trans = [{b: (0, False)} for b in BASE]
    sgens = [[] for _ in BASE]

    def grow(level):
        t = trans[level]
        queue = list(t)
        while queue:
            pt = queue.pop(0)
            for s in sgens[level]:
                q = P.perm(s)[pt]
                if q not in t:
                    t[q] = P.mul(s, t[pt])
                    queue.append(q)

    def add(ref, level):
        for i in range(level + 1):
            sgens[i].append(ref)
            grow(i)

    def sift(ref, start):
        for i in range(start, len(BASE)):
            pt = P.perm(ref)[BASE[i]]
            if pt not in trans[i]:
                return i, ref
            ref = P.mul(P.inverse(trans[i][pt]), ref)
        return len(BASE), ref

    add((1, False), 0)
    add((2, False), 0)

    def order():
        out = 1
        for t in trans:
            out *= len(t)
        return out

    changed = True
    while changed and order() != ORDER:
        changed = False
        for i in reversed(range(len(BASE))):
            for pt in list(trans[i]):
                for s in list(sgens[i]):
                    q = P.perm(s)[pt]
                    sg = P.mul(P.inverse(trans[i][q]), P.mul(s, trans[i][pt]))
                    lvl, r = sift(sg, i + 1)
                    if P.perm(r) != ID:
                        assert lvl < len(BASE)
                        add(r, lvl)
                        changed = True
                        break
                if changed:
                    break
            if changed:
                break
    assert order() == ORDER, order()

    # strong generators, each with the first base point it moves
    strong = []
    seen = set()
    for lvl in range(len(BASE)):
        for ref in sgens[lvl]:
            ref = (ref[0], False)               # a generator or its inverse: same group
            if ref[0] in seen:
                continue
            f = P.perm(ref)
            first = next(i for i, b in enumerate(BASE) if f[b] != b)
            if first == lvl:
                seen.add(ref[0])
                strong.append((ref[0], lvl))

    # the part of the program the strong generators depend on, renumbered
    need = set()
    stack = [n for n, _ in strong]
    while stack:
        n = stack.pop()
        if n in need or n < ngen:
            continue
        need.add(n)
        i, _, j, _ = P.instr[n - ngen]
        stack += [i, j]
    keep = sorted(need)
    new = {i: i for i in range(ngen)}
    for k, n in enumerate(keep):
        new[n] = ngen + k
    gprog = [(new[P.instr[n - ngen][0]], P.instr[n - ngen][1],
              new[P.instr[n - ngen][2]], P.instr[n - ngen][3]) for n in keep]

    # transversals rebuilt from the strong generators alone, as Schreier trees
    levels = []
    for i, b in enumerate(BASE):
        own = [P.elems[n] for n, lvl in strong if lvl == i]
        gens = [P.elems[n] for n, lvl in sorted(strong, key=lambda t: t[1]) if lvl >= i]
        size = 1 + len(gens)                    # entry 0 is the identity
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
        levels.append({"b": b, "own": own, "prog": prog,
                       "tab": [t[p][0] if p in t else None for p in range(N)]})
    return gprog, levels


def gens_from(levels, i):
    return [g for lv in levels[i:] for g in lv["own"]]


def check(levels):
    """The tests that the Lean kernel repeats."""
    def sift(x, start):
        for lv in levels[start:]:
            u = lv["tab"][x[lv["b"]]]
            if u is None:
                return False
            x = mul(inv(u), x)
        return x == ID

    count = 0
    for i, lv in enumerate(levels):
        b = lv["b"]
        assert lv["tab"][b] == ID
        for p, u in enumerate(lv["tab"]):
            assert u is None or u[b] == p
        for g in gens_from(levels, i + 1):
            assert g[b] == b
        for s in gens_from(levels, i):
            for u in lv["tab"]:
                if u is not None:
                    count += 1
                    assert sift(mul(s, u), i)
    assert sift(G1, 0) and sift(G2, 0)
    order = 1
    for lv in levels:
        order *= sum(u is not None for u in lv["tab"])
    assert order == ORDER
    return count


if __name__ == "__main__":
    gprog, levels = build()
    print("global program", len(gprog), "own", [len(lv["own"]) for lv in levels],
          "tree programs", [len(lv["prog"]) for lv in levels],
          "orbits", [sum(u is not None for u in lv["tab"]) for lv in levels])
    print("closure sifts", check(levels))
