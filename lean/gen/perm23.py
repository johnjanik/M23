"""Permutations of {0,...,22} as functions, composed right to left (as in Mathlib).

The papers print cycles in the right-action convention (products read left to
right, a cycle (a b c) sends a to b).  The map x -> x^-1 turns that group into
the group of functions under composition, so a printed cycle (a b c ...) is
entered here as the function sending b to a, c to b, and so on.  Points are
shifted from 1..23 to 0..22.
"""
N = 23
ID = tuple(range(N))


def mul(f, g):
    """f after g."""
    return tuple(f[g[i]] for i in range(N))


def inv(f):
    out = [0] * N
    for i, j in enumerate(f):
        out[j] = i
    return tuple(out)


def conj(h, f):
    """h f h^-1."""
    return mul(mul(h, f), inv(h))


def power(f, k):
    out = ID
    for _ in range(k):
        out = mul(f, out)
    return out


def code(f):
    """The base 32 number whose i-th digit is f(i)."""
    return sum(f[i] << (5 * i) for i in range(N))


def from_printed_cycles(cycles):
    """The function attached to cycles printed in the right-action convention."""
    r = list(range(N))
    for cyc in cycles:
        c = [x - 1 for x in cyc]
        for a, b in zip(c, c[1:] + c[:1]):
            r[a] = b
    assert sorted(r) == list(range(N))
    return inv(tuple(r))


G1_CYCLES = [[1, 11], [2, 23], [3, 8], [4, 16], [5, 21], [7, 20], [15, 19], [18, 22]]
G2_CYCLES = [[1, 2, 3, 4, 10, 11, 12, 7, 19, 18, 8, 6, 9, 16, 17, 21, 22, 5, 14, 20, 13, 15, 23]]
G3_CYCLES = [[1, 2, 11, 10, 16, 9, 6, 3, 23, 19, 20, 14, 21, 17, 4, 8, 22, 5, 18, 15, 13, 7, 12]]

# [Janik26, Table 1]: (g2 ; g3) for orbits 0..6, common first entry g1 as above.
TABLE1 = [
    ([1, 13, 19, 12, 4, 18, 10, 23, 16, 2, 15, 3, 20, 21, 7, 5, 14, 6, 11, 9, 22, 8, 17],
     [1, 17, 3, 19, 13, 11, 6, 14, 21, 7, 5, 20, 8, 18, 16, 2, 4, 12, 15, 23, 10, 22, 9]),
    ([1, 8, 17, 10, 19, 14, 21, 11, 5, 6, 4, 13, 20, 22, 2, 18, 3, 15, 12, 23, 9, 16, 7],
     [1, 20, 13, 16, 9, 2, 18, 23, 12, 19, 10, 17, 3, 22, 7, 4, 6, 21, 14, 15, 8, 11, 5]),
    ([1, 3, 21, 22, 8, 15, 20, 9, 5, 4, 6, 19, 23, 18, 11, 16, 13, 14, 12, 17, 7, 10, 2],
     [1, 23, 15, 3, 11, 22, 5, 9, 7, 17, 12, 14, 13, 4, 21, 8, 18, 2, 10, 20, 19, 6, 16]),
    ([1, 12, 15, 21, 2, 10, 8, 18, 9, 4, 14, 17, 19, 7, 13, 5, 20, 16, 11, 22, 6, 23, 3],
     [1, 8, 10, 23, 6, 18, 3, 2, 5, 13, 20, 21, 19, 17, 14, 16, 7, 15, 12, 11, 4, 9, 22]),
    ([1, 22, 9, 13, 20, 3, 10, 6, 18, 14, 17, 21, 19, 11, 4, 5, 8, 12, 16, 7, 23, 15, 2],
     [1, 23, 20, 13, 9, 18, 6, 10, 8, 21, 17, 14, 22, 11, 15, 2, 19, 5, 16, 12, 3, 7, 4]),
    ([1, 9, 4, 22, 2, 13, 10, 16, 7, 18, 6, 20, 5, 15, 3, 17, 21, 12, 19, 11, 8, 14, 23],
     [1, 2, 18, 20, 6, 22, 16, 10, 13, 23, 14, 3, 19, 12, 5, 7, 4, 9, 11, 15, 21, 17, 8]),
    ([1, 18, 3, 12, 13, 14, 10, 15, 9, 22, 5, 7, 11, 2, 16, 20, 8, 17, 23, 19, 6, 4, 21],
     [1, 5, 18, 11, 20, 4, 6, 15, 10, 14, 13, 12, 8, 7, 21, 16, 23, 17, 3, 22, 9, 19, 2]),
]

G1 = from_printed_cycles(G1_CYCLES)
G2 = from_printed_cycles(G2_CYCLES)
G3 = from_printed_cycles(G3_CYCLES)
assert mul(mul(G1, G2), G3) == ID
