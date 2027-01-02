"""Exhaust all Frobenius choices for the fixed seven local labels at 23.

The core, marked positions and inertia are held fixed. PatchData.transport
then means that the induced permutation of the five positions is flip.
These are local indices, independent of the complex Nielsen row numbers.
"""
from collections import Counter
from itertools import permutations

ID = tuple(range(7))
POS = (0, 1, 2, 3, 3, 4, 4)
FLIP = (0, 2, 1, 4, 3)
I = (0, 1, 2, 4, 3, 6, 5)
F = (0, 2, 1, 5, 6, 3, 4)


def compose(p, q):
    return tuple(p[x] for x in q)


def cycles(p):
    seen = set()
    out = []
    for start in ID:
        if start not in seen and p[start] != start:
            cycle = []
            x = start
            while x not in seen:
                seen.add(x)
                cycle.append(str(x))
                x = p[x]
            out.append("(" + " ".join(cycle) + ")")
    return "".join(out) or "id"


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    assert compose(POS, I) == POS and compose(I, I) == ID
    # A different test varies the labelling itself. The square condition is
    # preserved under conjugation, so it cannot select a particular Nielsen row.
    counts = Counter()
    for e in permutations(ID):
        def relabel(g):
            return tuple(e[g[e.index(x)]] for x in ID)
        i, f = relabel(I), relabel(F)
        assert compose(f, f) == ID
        fixed = [x for x in ID if i[x] == f[x] == x]
        assert fixed == [e[0]]
        counts.update(fixed)
    assert counts == Counter({x: 720 for x in ID})
    print("Varying labels, joint singleton frequencies", sorted(counts.items()))

    # Now fix the labels and vary only the Frobenius permutation.
    wrong = compose((0, 1, 2, 4, 3, 5, 6), F)  # NegativeControl.wrong
    old, commuting, accepted = set(), set(), set()
    for count, p in enumerate(permutations(ID), 1):
        if compose(POS, p) != compose(FLIP, POS):
            continue
        old.add(p)
        if compose(p, I) == compose(I, p):
            commuting.add(p)
        square = compose(p, p)
        if square == ID:
            accepted.add(p)
        group = {ID, I, p, compose(I, p)}
        assert len(group) == 4
        assert all(compose(a, b) in group for a in group for b in group)
        fixed = [x for x in ID if I[x] == p[x] == x]
        orbits = {frozenset(g[x] for g in group) for x in ID}
        assert fixed == [0] and orbits == {
            frozenset([0]), frozenset([1, 2]), frozenset([3, 4, 5, 6])}
        assert square in (ID, I)
        result = "PASS" if p in accepted else "REJECT"
        if p == wrong:
            result += " (Lean counterexample)"
        print(cycles(p), "square", cycles(square), "group",
              "V4" if square == ID else "C4", result)
    assert count == 5040 and len(old) == 4 and commuting == old
    assert accepted == {F, compose(I, F)}
    assert old - accepted == {wrong, compose(I, wrong)}
    print(f"Tested {count} permutations. Marked transport {len(old)}, "
          f"also commuting {len(commuting)}, square one {len(accepted)}.")
    print("All four have joint fixed set {0} and orbit sizes 1, 2, 4.")


if __name__ == "__main__":
    main()
