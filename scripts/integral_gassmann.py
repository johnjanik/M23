#!/usr/bin/env python3
"""The duad and heptad lattices of M23 over the l-adic integers.

The permutation modules Q[duads] and Q[heptads] of M23 are isomorphic: the stabilizer
L3(4):2_2 of a duad and the stabilizer 2^4:A7 of a heptad are Gassmann equivalent
([GM, Theorem D]; `card_fixedBy_duad_eq_heptad` in the Lean files).  So the Artin motives
of the two fields of degree 253 of an M23-polynomial are isomorphic.  This script decides
for which primes l the lattices Z_l[duads] and Z_l[heptads] are isomorphic as Z_l[M23]-
modules, which is the question for the l-adic etale realizations of the two fields.

Method.  For permutation modules, Hom_{R[G]}(R[H], R[D]) is the free R-module on the orbit
matrices of G on D x H, for every commutative ring R (an equivariant matrix is constant on
orbits).  M23 has three orbits on duads x heptads, given by |d n h| = 0, 1, 2 (checked
below); A0, A1, A2 are their incidence matrices, rows indexed by duads.  So Z_l[duads] and
Z_l[heptads] are isomorphic exactly when some a A0 + b A1 + c A2 is invertible modulo l: the
orbit matrices reduce onto Hom over F_l, and an integral matrix invertible modulo l is
invertible over Z_l.

Determinant.  Each A_k A2^T is equivariant on Q[duads], so it lies in the Bose-Mesner
algebra of the Johnson scheme J(23,2) (M23 is 4-transitive):

    A2 A2^T = 21 I + 5 R1 + R2,   A1 A2^T = 16 R1 + 8 R2,   A0 A2^T = 12 R2,

with R1, R2 the relations |d n d'| = 1, 0 (the constants are the Steiner numbers 21, 5, 1
of S(4,7,23); checked below).  R1 and R2 have eigenvalues (42, 19, -2) and (210, -20, 1) on
the parts of dimension 1, 22, 230.  Dividing det(M A2^T) by det(A2) gives

    |det(a A0 + b A1 + c A2)| = 2^263 3^126 |120a+112b+21c| |-5a+3b+2c|^22 |a-2b+c|^230,

which is checked here against exact determinants.  Hence:

* Z_l[duads] and Z_l[heptads] are isomorphic for every prime l other than 2 and 3, and not
  for l = 2, 3;
* over Z_2 and Z_3 every equivariant map between them has index divisible by 2^263 and 3^126
  respectively, and these powers are attained (the three linear forms can all be units).

A witness at l = 2 needs no determinant.  A map of F_2[duads] into a module V is fixed by
the image v of one duad, which is fixed by the duad's stabilizer.  The stabilizer has orbits
of sizes 2 and 21 on the points, so in the Golay code (weights 0, 7, 8, 11, 12, 15, 16, 23)
only 0 and the all-ones word are fixed: every equivariant map F_2[duads] -> Golay code has
rank at most 1, while F_2[heptads] maps onto the code, of dimension 12.  Dually F_2[duads]
maps onto the even-weight code (dimension 22) and F_2[heptads] reaches only its even Golay
part (dimension 11).

Writes data/integral_gassmann.json (or the path given with --out).

[GM] J. A. Janik, The Golay code and the arithmetic of the Mathieu M23 cover, paper/golay_m23.tex.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import flint  # noqa: E402
import numpy as np  # noqa: E402

from m23golay import m23  # noqa: E402
from m23golay.f2 import Span  # noqa: E402
from m23golay.perm import act_set, identity, inv, mul, mul_many  # noqa: E402

N = 23
PRIMES = (2, 3, 5, 7, 11, 23)          # the primes dividing |M23| = 2^7 3^2 5 7 11 23
GENS = (m23.G1, m23.G2)
KAPPA = (2, 263), (3, 126)             # the constant 2^263 3^126 of the determinant


def linear_forms(a: int, b: int, c: int) -> tuple[int, int, int]:
    """The eigenvalue forms on the parts 1, 22, 230 (up to the constant)."""
    return 120 * a + 112 * b + 21 * c, -5 * a + 3 * b + 2 * c, a - 2 * b + c


def predicted_abs_det(a: int, b: int, c: int) -> int:
    l1, l22, l230 = linear_forms(a, b, c)
    return 2 ** 263 * 3 ** 126 * abs(l1) * abs(l22) ** 22 * abs(l230) ** 230


# ---------------------------------------------------------------------------------------
# Sets, orbits, stabilizers
# ---------------------------------------------------------------------------------------

def the_duads() -> list[frozenset[int]]:
    return [frozenset(p) for p in itertools.combinations(range(N), 2)]


def the_heptads() -> list[frozenset[int]]:
    return sorted(m23.steiner(), key=sorted)


def orbits_on_pairs(D, H) -> list[list[tuple[int, int]]]:
    """Orbits of <g1, g2> on D x H, by union-find."""
    di = {d: i for i, d in enumerate(D)}
    hi = {h: i for i, h in enumerate(H)}
    nH = len(H)
    gD = [[di[act_set(d, g)] for d in D] for g in GENS]
    gH = [[hi[act_set(h, g)] for h in H] for g in GENS]
    parent = list(range(len(D) * nH))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a in range(len(D)):
        for b in range(nH):
            x = a * nH + b
            for k in range(len(GENS)):
                rx, ry = find(x), find(gD[k][a] * nH + gH[k][b])
                if rx != ry:
                    parent[rx] = ry
    orbits: dict[int, list[tuple[int, int]]] = {}
    for x in range(len(D) * nH):
        orbits.setdefault(find(x), []).append(divmod(x, nH))
    return sorted(orbits.values(), key=len)


def transversal(x0, act):
    """{x: u} with act(x0, u) = x, over the orbit of x0 under <g1, g2>."""
    trans = {x0: identity(N)}
    queue = [x0]
    while queue:
        x = queue.pop()
        for g in GENS:
            y = act(x, g)
            if y not in trans:
                trans[y] = mul(trans[x], g)
                queue.append(y)
    return trans


def schreier_generators(x0, act):
    """Generators of the stabilizer of x0 (Schreier's lemma)."""
    trans = transversal(x0, act)
    gens = set()
    for x, u in trans.items():
        for g in GENS:
            s = mul_many(u, g, inv(trans[act(x, g)]))
            if s != identity(N):
                gens.add(s)
    return trans, sorted(gens)


def point_orbits(gens) -> list[frozenset[int]]:
    seen, out = set(), []
    for x in range(N):
        if x in seen:
            continue
        orb, queue = {x}, [x]
        while queue:
            y = queue.pop()
            for g in gens:
                if g[y] not in orb:
                    orb.add(g[y])
                    queue.append(g[y])
        seen |= orb
        out.append(frozenset(orb))
    return sorted(out, key=len)


def mask(s) -> int:
    return sum(1 << i for i in s)


def act_mask(v: int, g) -> int:
    return sum(1 << g[i] for i in range(N) if v >> i & 1)


def equivariant_images(x0, act, target_contains, target_dim):
    """For each v in the target fixed by Stab(x0): the rank of x -> u_x(v)."""
    trans, stab = schreier_generators(x0, act)
    orbs = point_orbits(stab)
    out = []
    for choice in itertools.product((0, 1), repeat=len(orbs)):
        v = sum(mask(o) for o, bit in zip(orbs, choice) if bit)
        if not target_contains(v):
            continue
        span = Span(act_mask(v, u) for u in trans.values())
        out.append({"weight": v.bit_count(), "rank": span.dim})
    return {"stabilizer_orbit_sizes_on_points": [len(o) for o in orbs],
            "fixed_vectors_in_target": len(out),
            "max_rank": max(r["rank"] for r in out),
            "target_dim": target_dim,
            "maps": sorted(out, key=lambda r: r["weight"])}


# ---------------------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / "data" / "integral_gassmann.json")
    args = ap.parse_args()

    D, H = the_duads(), the_heptads()
    assert len(D) == len(H) == 253

    # 1. Three orbits on duads x heptads, separated by |d n h|.
    orbits = orbits_on_pairs(D, H)
    orbit_rows = []
    for orb in orbits:
        sizes = {len(D[i] & H[j]) for i, j in orb}
        assert len(sizes) == 1
        orbit_rows.append({"intersection": sizes.pop(), "size": len(orb)})
    assert len(orbits) == 3 and sorted(r["intersection"] for r in orbit_rows) == [0, 1, 2]

    A = [np.array([[1 if len(d & h) == k else 0 for h in H] for d in D], dtype=np.int64)
         for k in range(3)]
    R1 = np.array([[1 if len(d & e) == 1 else 0 for e in D] for d in D], dtype=np.int64)
    R2 = np.array([[1 if (d != e and not d & e) else 0 for e in D] for d in D], dtype=np.int64)
    I = np.eye(253, dtype=np.int64)

    # 2. The Johnson-scheme identities behind the determinant.
    johnson = {
        "A2 A2^T = 21 I + 5 R1 + R2": bool((A[2] @ A[2].T == 21 * I + 5 * R1 + R2).all()),
        "A1 A2^T = 16 R1 + 8 R2": bool((A[1] @ A[2].T == 16 * R1 + 8 * R2).all()),
        "A0 A2^T = 12 R2": bool((A[0] @ A[2].T == 12 * R2).all()),
    }
    assert all(johnson.values())
    # eigenvalues of R1, R2 on the parts 1, 22, 230, from their minimal polynomials
    for R, ev in ((R1, (42, 19, -2)), (R2, (210, -20, 1))):
        P = flint.fmpz_mat((R - ev[0] * I).tolist())
        for e in ev[1:]:
            P = P * flint.fmpz_mat((R - e * I).tolist())
        assert all(P[i, j] == 0 for i in range(253) for j in range(253))
        for e in ev:   # each eigenvalue occurs
            assert flint.fmpz_mat((R - e * I).tolist()).rank() < 253

    # 3. The determinant formula against exact determinants.
    rng = random.Random(253)
    tests = [(0, 0, 1), (0, 1, 1), (1, 0, 0), (0, 1, 0), (1, 1, 1), (2, -1, 3)]
    tests += [tuple(rng.randint(-5, 5) for _ in range(3)) for _ in range(4)]
    det_checks = []
    for a, b, c in tests:
        Mx = a * A[0] + b * A[1] + c * A[2]
        det = abs(int(flint.fmpz_mat(Mx.tolist()).det()))
        pred = predicted_abs_det(a, b, c)
        det_checks.append({"abc": [a, b, c], "agrees": det == pred,
                           "log2_abs_det": round(det.bit_length() - 1, 0) if det else None})
        assert det == pred, (a, b, c)

    # 3b. One map that is an isomorphism over Z[1/6]: the three linear forms take the values
    #     1, -24, -12 at (a, b, c) = (1, 1, -11), so |det| = 2^263 3^126 24^22 12^230.
    Mx = A[0] + A[1] - 11 * A[2]
    det = abs(int(flint.fmpz_mat(Mx.tolist()).det()))
    assert linear_forms(1, 1, -11) == (1, -24, -12)
    assert det == 2 ** 789 * 3 ** 378 == predicted_abs_det(1, 1, -11)
    global_iso = {"abc": [1, 1, -11], "forms": [1, -24, -12], "abs_det": "2^789 3^378",
                  "isomorphism_over": "Z[1/6]"}

    # 4. Ranks modulo l over all combinations (up to scalars).
    ranks = {}
    for ell in PRIMES:
        reps = [(1, b, c) for b in range(ell) for c in range(ell)]
        reps += [(0, 1, c) for c in range(ell)] + [(0, 0, 1)]
        counts: dict[int, int] = {}
        best, example = -1, None
        for a, b, c in reps:
            Mx = (a * A[0] + b * A[1] + c * A[2]) % ell
            r = flint.nmod_mat(Mx.tolist(), ell).rank()
            counts[r] = counts.get(r, 0) + 1
            if r > best:
                best, example = r, [a, b, c]
            # the formula: invertible mod l iff l does not divide 2^263 3^126 L1 L22 L230
            unit = all(x % ell for x in linear_forms(a, b, c)) and ell not in (2, 3)
            assert (r == 253) == unit, (ell, a, b, c, r)
        ranks[str(ell)] = {"combinations": len(reps), "max_rank": best,
                           "example_of_max": example,
                           "full_rank_combinations": counts.get(253, 0),
                           "rank_counts": {str(k): v for k, v in sorted(counts.items())}}

    # 5. Smallest index at 2 and 3: the three forms can all be units.
    min_val = {}
    for ell, e in KAPPA:
        ok = any(all(x % ell for x in linear_forms(a, b, c))
                 for a in range(ell) for b in range(ell) for c in range(ell))
        assert ok
        min_val[str(ell)] = e

    # 6. The Golay witness at 2, and its dual.
    golay = Span(mask(h) for h in H)
    assert golay.dim == 12
    even_check = lambda v: v.bit_count() % 2 == 0  # noqa: E731
    witness = {
        "duads_to_golay": equivariant_images(D[0], act_set, lambda v: v in golay, golay.dim),
        "heptads_to_golay": equivariant_images(H[0], act_set, lambda v: v in golay, golay.dim),
        "duads_to_even_weight": equivariant_images(D[0], act_set, even_check, 22),
        "heptads_to_even_weight": equivariant_images(H[0], act_set, even_check, 22),
    }
    assert witness["duads_to_golay"]["max_rank"] == 1
    assert witness["heptads_to_golay"]["max_rank"] == 12
    assert witness["duads_to_even_weight"]["max_rank"] == 22
    assert witness["heptads_to_even_weight"]["max_rank"] == 11

    iso = {str(ell): ranks[str(ell)]["max_rank"] == 253 for ell in PRIMES}
    out = {
        "description": "Z_l-isomorphism of the permutation lattices of M23 on the 253 duads and "
                       "the 253 heptads (rows of A_k indexed by duads, columns by heptads).",
        "orbits_on_duads_x_heptads": orbit_rows,
        "johnson_identities": johnson,
        "determinant": "|det(a A0 + b A1 + c A2)| = 2^263 3^126 |120a+112b+21c| "
                       "|-5a+3b+2c|^22 |a-2b+c|^230",
        "determinant_checks": det_checks,
        "ranks_mod_l": ranks,
        "isomorphic_over_Z_l": iso,
        "isomorphic_over_Z_l_for_l_not_dividing_order": True,
        "least_valuation_of_det": min_val,
        "golay_witness_at_2": witness,
        "isomorphism_over_Z_1_6": global_iso,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out, indent=1) + "\n")
    for ell in PRIMES:
        r = ranks[str(ell)]
        print(f"l = {ell:2d}: max rank {r['max_rank']:3d} over {r['combinations']} combinations"
              f" -> {'isomorphic' if iso[str(ell)] else 'NOT isomorphic'} over Z_{ell}")
    print("least valuation of the determinant:", min_val)
    for k, v in witness.items():
        print(f"{k}: stabilizer orbits {v['stabilizer_orbit_sizes_on_points']}, "
              f"fixed vectors {v['fixed_vectors_in_target']}, max rank {v['max_rank']} "
              f"of {v['target_dim']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
