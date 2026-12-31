#!/usr/bin/env python3
"""Artin L-data of the M23-fields of f1 and f2.

Let f be f1 or f2 of [HJLPPZ26] and L its splitting field, with Gal(L/Q) = M23.  For each of
the 17 irreducible characters chi of M23 this script assembles what defines the Artin
L-function L(s, chi):

  * the conductor: at a ramified prime the inertia group I has a normal Sylow p-subgroup P and
    the ramification filtration is I > P = ... = P > 1 with one break b, so
        f_p(chi) = codim V^I + b |P|/|I| codim V^P;
    b is found from the discriminant of the stem field (GAP, scripts/gap/artin_ldata.g);
  * the Euler factor at a ramified prime: the eigenvalues of Frobenius on V^I;
  * the gamma factor Gamma_R(s)^a Gamma_R(s+1)^b, a, b = (chi(1) +- chi(c))/2, c the class 2A of
    complex conjugation (f has seven real roots);
  * the root number, which is +1 for the seven orthogonal characters (Froehlich-Queyrut) and is
    not computed for the five pairs of complex characters;
  * the class of Frobenius at every unramified prime below a bound.  Twelve classes are
    determined by the factorization of f mod p.  The cycle types 1^2 7^3, 1 11^2, 2 7 14,
    3 5 15 and 23 each belong to two classes, inverse to each other; they are told apart by the
    Steiner system on the p-adic roots (scripts/golay_trace_formula.py, class Fibre), which is
    found from the known value of the Golay invariant J5(f).

Names of the classes.  The two classes of a pair are exchanged by a table automorphism, so
their names are a convention:
    7A, 11A, 15A   the classes of m23.class_representatives()["7AB"], ["11AB"], ["15AB"];
    14A            the class of the elements of order 14 whose square is in 7A;
    23A            the class of the generator g2 (as in lean/M23/Passport.lean).
With these names the class functions are those of the library table of GAP, whose power maps
send 14A to 7A.  The conductors, the gamma factors and the Euler factors at the ramified primes
do not depend on the names, with one exception: for f2 at 7 the two characters of degree 990
have two candidate factors, exchanged by complex conjugation, and the choice is not made here.

Writes data/artin_ldata.json.  Needs `gap` (with ctbllib and tomlib) and `gp` on PATH.
About one minute on four cores for the default bound 1000.

Usage:  artin_ldata.py [--bound B] [--jobs J]
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from math import lcm, log10
from multiprocessing import Pool
from pathlib import Path

from flint import fmpq_poly, nmod_poly

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
import golay_trace_formula as gtf  # noqa: E402
from m23golay import m23  # noqa: E402
from m23golay.perm import cycle_type, inv, mul  # noqa: E402

FIELDS = ("f1", "f2")
PLAIN = {(1,) * 23: "1A", (1,) * 7 + (2,) * 8: "2A", (1,) * 5 + (3,) * 6: "3A",
         (1, 1, 1, 2, 2, 4, 4, 4, 4): "4A", (1, 1, 1, 5, 5, 5, 5): "5A",
         (1, 2, 2, 3, 3, 6, 6): "6A", (1, 2, 4, 8, 8): "8A"}
SPLIT = {(1, 1, 7, 7, 7): "7AB", (1, 11, 11): "11AB", (2, 7, 14): "14AB", (3, 5, 15): "15AB",
         (23,): "23AB"}
CYCLE_TYPES = {**{v: k for k, v in PLAIN.items()},
               **{v[:-2] + s: k for k, v in SPLIT.items() for s in "AB"}}


# ---------------------------------------------------------------- names of the split classes

def conventions() -> dict[str, str]:
    """The name of the class of m23.class_representatives()[key], for each split cycle type."""
    reps = m23.class_representatives()
    basis = gtf.g0_basis()
    g7, g14, g23 = reps["7AB"], reps["14AB"], reps["23AB"]
    # the trace on the even Golay code separates an element of order 7 from its inverse
    assert gtf.trace_on(basis, g7) != gtf.trace_on(basis, inv(g7))
    sq = mul(g14, g14)
    assert tuple(sorted(cycle_type(sq))) == (1, 1, 7, 7, 7)
    return {"7AB": "7A", "11AB": "11A", "15AB": "15A",
            "14AB": "14A" if gtf.trace_on(basis, sq) == gtf.trace_on(basis, g7) else "14B",
            "23AB": "23A" if m23.conjugator_in_group(g23, m23.G2) is not None else "23B"}


def class_name(key: str, flag: str, conv: dict[str, str]) -> str:
    """The class of an element that the labelling places with the representative ('A') or with
    its inverse ('B')."""
    name = conv[key]
    if flag == "A":
        return name
    return name[:-1] + ("B" if name[-1] == "A" else "A")


# ---------------------------------------------------------------- Frobenius at good primes

def primes_up_to(n: int) -> list[int]:
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


def frobenius(args):
    """(p, cycle type name, flag or None, diagnostics) for the Frobenius of f at p."""
    f, j5, p = args
    fp = nmod_poly([c % p for c in f], p)
    fac = fp.factor()[1]
    squarefree = all(e == 1 for _, e in fac)
    typ = tuple(sorted(g.degree() for g, _ in fac)) if squarefree else None
    if squarefree and typ in PLAIN:
        return p, PLAIN[typ], None, None
    k0 = lcm(*[g.degree() for g, _ in fac])
    # when f mod p has a repeated factor the roots are still distinct p-adically (p does not
    # ramify); they lie in an unramified extension whose degree is a multiple of k0
    ks = [k0] if squarefree else [k0 * m for m in (1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 23)]
    fib = gtf.Fibre(p, f, ks, False, 0)
    typ = fib.type
    if typ in PLAIN:
        return p, PLAIN[typ], None, {"squarefree_mod_p": False}
    key = SPLIT[typ]
    flag, ncand, near = fib.label(key, Fraction(j5))
    return p, key, flag, {"candidates": ncand, "best_wrong_agreement": near, "precision": fib.M,
                          "squarefree_mod_p": squarefree}


# ---------------------------------------------------------------- real roots

def real_roots(f) -> int:
    """The number of real roots of a squarefree integer polynomial (Sturm)."""
    seq = [fmpq_poly(f), fmpq_poly(f).derivative()]
    while seq[-1].degree() > 0:
        seq.append(-(seq[-2] % seq[-1]))
    assert seq[-1].degree() == 0, "the polynomial is not squarefree"

    def changes(signs):
        signs = [s for s in signs if s]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    lead = [1 if q[q.degree()] > 0 else -1 for q in seq]
    at_minus = [s * (-1) ** q.degree() for s, q in zip(lead, seq)]
    return changes(at_minus) - changes(lead)


# ---------------------------------------------------------------- GAP

def gap_list(s: str):
    return json.loads(re.sub(r"\s+", " ", s.replace("[ ]", "[]")))


def run_gap(entropy) -> dict:
    targets = []
    for name in FIELDS:
        for p, w in entropy[name].items():
            if w.get("ramified"):
                targets.append(
                    f'rec(name := "{name}", p := {p}, tom := {w["tom_class"]}, isize := {w["I_order"]}, '
                    f'stem := {json.dumps(w["stem_ef"])}, vdisc := {w["v_p_disc_stem"]})')
    tfile = Path(tempfile.mkdtemp()) / "targets.g"
    tfile.write_text("TARGETS := [\n" + ",\n".join(targets) + "];\n")
    r = subprocess.run(["gap", "-q", str(tfile), str(ROOT / "scripts" / "gap" / "artin_ldata.g")],
                       capture_output=True, text=True, timeout=3600, stdin=subprocess.DEVNULL)
    tags = ("LOCAL", "NAMES", "ORDERS", "CENTRALIZERS", "POWER2", "INDICATORS", "AUTOMORPHISMS",
            "VALUES", "EIGENVALUES")
    records = []                         # GAP breaks long lines; a record runs to the next tag
    for line in r.stdout.replace("\\\n", "").splitlines():
        if line.split("\t")[0] in tags:
            records.append(line)
        elif records:
            records[-1] += " " + line
    out, local = {}, {}
    for rec in records:
        parts = rec.split("\t")
        if parts[0] == "LOCAL":
            local[(parts[1], parts[2])] = (gap_list(parts[3]), gap_list(parts[4]))
        else:
            out[parts[0]] = gap_list(parts[1])
    missing = [k for k in ("NAMES", "VALUES", "EIGENVALUES") if k not in out]
    if missing or len(local) != len(targets):
        raise RuntimeError(f"GAP failed: {r.stdout[-400:]} {r.stderr[-400:]}")
    out["LOCAL"] = local
    return out


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--bound", type=int, default=1000, help="primes below this bound (default 1000)")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", default=str(ROOT / "data" / "artin_ldata.json"))
    args = ap.parse_args()

    res = json.loads((ROOT / "data" / "golay_resolvents.json").read_text())
    entropy = json.loads((ROOT / "data" / "artin_entropy.json").read_text())["fields"]
    signs = json.loads((ROOT / "data" / "frobenius_signs.json").read_text())
    gap = run_gap(entropy)

    names = gap["NAMES"]
    nchar = len(gap["VALUES"])
    assert len(names) == 17 and nchar == 17 and gap["AUTOMORPHISMS"] == 16
    pos = {n: i for i, n in enumerate(names)}
    # the power map of the library table sends 14A to 7A, as the names of this script require
    assert gap["POWER2"][pos["14A"]] - 1 == pos["7A"] and gap["POWER2"][pos["14B"]] - 1 == pos["7B"]
    degrees = [row[0][0] for row in gap["VALUES"]]
    chi2a = [row[pos["2A"]][0] for row in gap["VALUES"]]
    characters = [{"name": f"chi{i + 1}", "degree": degrees[i], "indicator": gap["INDICATORS"][i],
                   "values": gap["VALUES"][i], "eigenvalues": gap["EIGENVALUES"][i]}
                  for i in range(nchar)]
    i22, i230 = degrees.index(22), degrees.index(230)
    conv = conventions()

    fields = {}
    for name in FIELDS:
        f, j5 = res[name]["f"], res[name]["J5"]
        assert f[-1] == 1
        nreal = real_roots(f)
        assert nreal == 7, "complex conjugation is not in 2A"
        gamma = [[(d + c) // 2, (d - c) // 2] for d, c in zip(degrees, chi2a)]
        root_number = [1 if characters[i]["indicator"] == 1 else None for i in range(nchar)]

        # ramified primes
        ramified, cond = {}, [dict() for _ in range(nchar)]
        for p, w in entropy[name].items():
            if not w.get("ramified"):
                continue
            (dsize, isize, psize, brk, n, nfrob), rows = gap["LOCAL"][(name, p)]
            assert (dsize, isize) == (w["D_order"], w["I_order"])
            fexp = [r[0] for r in rows]
            dim_i = [r[1] for r in rows]
            assert fexp[i22] == w["v_p_disc_stem"] and fexp[0] == 0
            perm = lambda v: v[0] + v[i22] + v[i230]          # the character on duads and heptads
            for key in ("ef_duads", "ef_heptads"):
                ef = w[key]
                # inertia orbits, and primes, of the fields of degree 253
                assert sum(fr for _, fr in ef) == perm(dim_i), (name, p, key)
                assert len(ef) == sum(rows[i][2][0][-1] for i in (0, i22, i230)), (name, p, key)
                if psize == 1:                                 # tame: the different has exponent e - 1
                    assert sum(fr * (e - 1) for e, fr in ef) == perm(fexp), (name, p, key)
            for i in range(nchar):
                cond[i][p] = fexp[i]
            ramified[p] = {
                "D": w["D"], "I": w["I"], "D_order": dsize, "I_order": isize, "wild_order": psize,
                "break": brk, "residue_degree": n, "frobenius_candidates": nfrob,
                "conductor_exponent": fexp, "dim_inertia_invariants": dim_i,
                # multiplicity of exp(2 pi i k / n), k = 1 .. n, among the eigenvalues of Frobenius
                # on V^I; two lists when the choice of Frobenius in D/I matters
                "frobenius_eigenvalues": [r[2] for r in rows],
                "determined": [len(r[2]) == 1 for r in rows],
            }
        conductor = [{"exponents": c, "log10": round(sum(e * log10(int(p)) for p, e in c.items()), 3)}
                     for c in cond]

        # unramified primes
        bad = {int(p) for p in ramified}
        todo = [(f, j5, p) for p in primes_up_to(args.bound) if p not in bad]
        with Pool(args.jobs) as pool:
            found = pool.map(frobenius, todo, chunksize=4)
        frob, diag = {}, {}
        for p, key, flag, info in found:
            frob[str(p)] = key if flag is None else class_name(key, flag, conv)
            if info:
                diag[str(p)] = info
        # the classes 23A, 23B against the signs of data/frobenius_signs.json
        pairs = {(frob[p], s) for p, s in signs[name].items() if p in frob}
        assert len({c for c, _ in pairs}) == len(pairs) == len({s for _, s in pairs}), pairs
        counts = Counter(frob.values())
        fields[name] = {
            "J5": j5, "real_roots": nreal, "complex_conjugation": "2A",
            "gamma_factor": gamma, "root_number": root_number,
            "ramified": ramified, "conductor": conductor,
            "frobenius": frob, "labelling": diag,
            "sign_of_23A_in_frobenius_signs": next((s for c, s in pairs if c == "23A"), None)
            or -next(s for c, s in pairs if c == "23B"),
            "class_counts": {n: counts.get(n, 0) for n in names},
        }
        print(f"{name}: conductor of chi_22 = 10^{conductor[i22]['log10']}, "
              f"{len(frob)} primes, {sum(1 for d in diag.values() if 'candidates' in d)} labelled, "
              f"23A/23B checked at {len(pairs) and sum(1 for p in signs[name] if p in frob)} primes")

    out = {
        "description": "Artin L-data of the M23-fields of f1 and f2: for each irreducible character "
                       "the conductor, the gamma factor Gamma_R(s)^a Gamma_R(s+1)^b as [a, b], the "
                       "root number where known, the eigenvalues of Frobenius on the inertia "
                       "invariants at the ramified primes, and the class of Frobenius at the "
                       "unramified primes below the bound. A character value [a, b, r, d] is "
                       "(a + b sqrt(r))/d. 'eigenvalues' lists, for each class, the multiplicity of "
                       "exp(2 pi i k / n), k = 1 .. n, n the order of the class.",
        "bound": args.bound,
        "conventions": {
            "class_of_representative": conv,
            "text": "7A, 11A, 15A: classes of m23.class_representatives(); 14A: squares in 7A; "
                    "23A: class of the generator g2. Each pair, with 7 and 14 together, can be "
                    "exchanged by a table automorphism.",
        },
        "classes": {"names": names, "orders": gap["ORDERS"], "centralizers": gap["CENTRALIZERS"],
                    "cycle_types": [list(CYCLE_TYPES[n]) for n in names]},
        "characters": characters,
        "fields": fields,
    }
    Path(args.out).write_text(json.dumps(out, indent=1) + "\n")
    print("wrote", args.out)


if __name__ == "__main__":
    main()
