"""The shadow test matrix of notes/M23_Artin_shadows.tex (Section 4).

Four distinctions that M23 makes over Q, against seven candidate shadows (realizations) that a
definition of the arithmetic curve over F_1 might keep.  Columns:
  A  the motive h(Spec F_23) / Q(0) of rank 22 against Q(0)^22;
  B  Frobenius in 23A against 23B (equivalently the 770-dimensional motive against its conjugate);
  C  the duad field against the heptad field (degree 253, equal zeta functions);
  D  the seven covers of the Nielsen class (2A, 23A, 23B).
Rows: Hodge/Gaussian shadow; Frobenius cycle types; Euler factors over Q; Euler factors over
the character fields; ramified local groups (and the real place); integral l-adic lattices;
the G-set.

Every entry is either asserted from a computation here (GAP character table of M23, the
permutation group, scripts/integral_gassmann.py, scripts/artin_entropy.py) or cited to a file of
the repository.  Writes data/shadow_matrix.json.  Needs `gap` (>= 4.12 with ctbllib) on PATH.
"""
import argparse
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def gap_facts():
    out = subprocess.run(["gap", "-q", str(ROOT / "scripts" / "gap" / "artin_shadows.g")],
                         capture_output=True, text=True, timeout=1800).stdout
    facts, gclass = {}, []
    for line in out.splitlines():
        if "\t" not in line:
            continue
        key, val = line.split("\t", 1)
        val = json.loads(re.sub(r"\btrue\b", "true", val.replace("[ ]", "[]")))
        if key == "GCLASS":
            gclass.append(val)
        else:
            facts[key] = val
    facts["GCLASS"] = gclass
    return facts


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default=str(ROOT / "data" / "shadow_matrix.json"))
    args = ap.parse_args()
    F = gap_facts()
    names = F["CLASSES"]
    i23a, i23b = names.index("23a"), names.index("23b")
    irr = {int(k[4:]): v for k, v in F.items() if k.startswith("IRR_")}
    eig = {int(k[6:]): v for k, v in F.items() if k.startswith("EIG23_")}

    # --- facts asserted from GAP -------------------------------------------------------------
    assert F["POWERMAP_5"][i23a] == i23b + 1 and F["POWERMAP_22"][i23a] == i23b + 1   # 23a^5, 23a^-1 lie in 23b
    assert F["POWERMAP_2"][i23a] == i23a + 1                                          # 2 is a square mod 23
    assert F["RATIONAL_IRR_EQUAL_ON_23"] is True
    separating = sorted(k for k, v in irr.items() if v[2][i23a] != v[2][i23b])
    assert [irr[k][0] for k in separating] == [770, 770]
    chi770 = irr[separating[0]]
    assert (chi770[2][i23a], chi770[2][i23b]) == ("b23", "-1-b23")
    qr = sorted({k * k % 23 for k in range(1, 23)})
    m = eig[separating[0]][0]                       # multiplicity of E(23)^k, k = 1..23, on 23a
    assert all(m[k - 1] == (34 if k in qr else 33) for k in range(1, 23)) and m[22] == 33
    assert F["PERMCHAR_DUADS"] == F["PERMCHAR_HEPTADS"]
    assert F["DECOMP_2"] == F["DECOMP_3"]
    constituents = [irr[i + 1][0] for i, c in enumerate(F["DECOMP_2"]) for _ in range(c)]
    assert constituents == [1, 22, 230]
    assert all(c[3] == c[4] for c in F["GCLASS"])                # equal cycle types on duads and heptads
    assert F["STABILIZERS"][2] is False                          # not conjugate in S23
    cyc23 = [c[2] for c in F["GCLASS"] if c[0] == 23]
    assert cyc23 == [[23], [23]]

    # --- facts from the repository's data ------------------------------------------------------
    integral = json.loads((ROOT / "data" / "integral_gassmann.json").read_text())
    iso = integral["isomorphic_over_Z_l"]
    assert [l for l, v in iso.items() if not v] == ["2", "3"]
    ent = json.loads((ROOT / "data" / "artin_entropy.json").read_text())["fields"]
    local_sep = {f: sorted(int(p) for p, e in ent[f].items() if e["ramified"] and not e["duads_heptads_same_ef"])
                 for f in ent}
    local_same = {f: sorted(int(p) for p, e in ent[f].items() if e["ramified"] and e["duads_heptads_same_ef"])
                  for f in ent}
    assert local_sep == {"f1": [2], "f2": [2]}
    nielsen = json.loads((ROOT / "data" / "passports_C_23A_23B.json").read_text())["2A"]
    assert (nielsen["size"], nielsen["genus"], nielsen["real_classes"]) == (7, 4, 3)
    signs = json.loads((ROOT / "data" / "frobenius_signs.json").read_text())
    sign_counts = {f: {"+1": sum(1 for v in s.values() if v == 1), "-1": sum(1 for v in s.values() if v == -1)}
                   for f, s in signs.items()}

    Y, N, O = "separates", "does not separate", "separates once an orientation is fixed"
    rows = {
        "Hodge/Gaussian": {
            "A": (N, "Artin motives are pure of weight 0 and Hodge type (0,0): the Gaussian shadow has variance 0 for both."),
            "B": (N, "Weight 0, type (0,0)."),
            "C": (N, "Weight 0, type (0,0)."),
            "D": (N, "All seven covers have genus 4 (h^{1,0} = h^{0,1} = 4), data/passports_C_23A_23B.json."),
        },
        "Frobenius cycle types": {
            "A": (Y, "Frob_p acts on the 23 roots with a nontrivial cycle type unless p splits completely."),
            "B": (N, "Both classes act on the 23 points as one 23-cycle (GAP)."),
            "C": (N, "Every class of M23 has the same cycle type on duads and on heptads (GAP, all 17 classes)."),
            "D": (N, "The local monodromy classes (2A, 23A, 23B) are the same for all seven (definition of the Nielsen class)."),
        },
        "Euler factors over Q": {
            "A": (Y, "det(1 - Frob_p T) on the 22 is (1-T)^22 only at completely split p."),
            "B": (N, "All 12 rational irreducible characters take equal values on 23a and 23b (GAP); 23a^5 and 23a^-1 lie in 23b."),
            "C": (N, "Equal permutation characters 1 + 22 + 230 (GAP), so equal zeta functions (Lean: dedekindZeta_duadField_eq_heptadField)."),
            "D": ("separates the rational cover from the other six only",
                  "The Hurwitz scheme is Spec Q + Spec L, L sextic (paper/golay_m23.tex, Section 7): Q-rational invariants are constant on the Galois orbit of six."),
        },
        "Euler factors over character fields": {
            "A": (Y, "As over Q."),
            "B": (O, "chi_770(23a) = b23, chi_770(23b) = -1-b23 (GAP); the eigenvalue E(23)^k of 23a on chi_770 has multiplicity 34 for k a nonzero square mod 23 and 33 otherwise. The trace in E = End(M_1540) = Q(sqrt(-23)) is canonical; naming it b23 is an orientation."),
            "C": (N, "Q[duads] and Q[heptads] are isomorphic, so every twisted L-function agrees."),
            "D": ("not tested", ""),
        },
        "Ramified local groups (and the real place)": {
            "A": (Y, "Nontrivial inertia at 2, 3, 23 (f1) and 2, 7, 23 (f2)."),
            "B": (N, "Inertia at 23 is 23:11, which contains elements of both classes; no other ramified group has order divisible by 23 (scripts/artin_entropy.py)."),
            "C": (Y + " at p = 2 only",
                  "The primes [e, f] of the duad and heptad fields differ at 2 for f1 (D = A4:C4, I = A4) and f2 (D = 2^4:15:4, I = 2^4:15), and agree at " +
                  ", ".join(f"{p} ({f})" for f in local_same for p in local_same[f]) + " (data/artin_entropy.json)."),
            "D": ("separates the rational cover from the other real ones",
                  "Complex conjugation fixes 3 of the 7 classes; the rational cover is the only one with two real ovals (README, Result E)."),
        },
        "Integral l-adic lattices": {
            "A": (Y, "Already rationally."),
            "B": (O, "With coefficients in O_E, as over the character field."),
            "C": (Y + " at l = 2, 3 only", "Z_l[duads] and Z_l[heptads] are isomorphic exactly for l not 2, 3; one map A0 + A1 - 11 A2 is an isomorphism over Z[1/6] (data/integral_gassmann.json, Lean: no_equivariant_equiv over F_2)."),
            "D": ("not separated by the dimensions tested", "dim H^1(P^1, j_* G_0) = dim H^1(P^1, j_* Q) = 4 and dim H^1(P^1, j_* P_0) = 8 for all seven triples (paper/golay_m23.tex, Section 9); equal dimensions do not decide isomorphism."),
        },
        "G-set": {
            "A": (Y, "Different G-sets (23 points against 22 fixed points)."),
            "B": (Y, "The Steiner sign of the Frobenius permutation (data/frobenius_signs.json: " +
                  "; ".join(f"{f}: {c['+1']} primes +1, {c['-1']} primes -1" for f, c in sign_counts.items()) + ")."),
            "C": (Y, "Non-conjugate stabilizers L3(4):2 and 2^4:A7 (GAP; Lean: stabilizers_not_conj)."),
            "D": (Y, "Seven distinct Nielsen classes of branch-cycle triples (data/passports_C_23A_23B.json)."),
        },
    }
    out = {
        "description": __doc__.split("\n\n")[1].strip(),
        "columns": {"A": "22 against Q(0)^22", "B": "Frobenius in 23A against 23B",
                    "C": "duad field against heptad field", "D": "the seven covers of the Nielsen class (2A,23A,23B)"},
        "matrix": {r: {c: {"verdict": v[0], "evidence": v[1]} for c, v in cols.items()} for r, cols in rows.items()},
        "facts": {
            "classes": names, "class_sizes": F["CLASS_SIZES"],
            "power_maps": {k: F[k] for k in F if k.startswith("POWERMAP_")},
            "irreducibles": {k: {"degree": v[0], "conductor": v[1], "values": v[2]} for k, v in irr.items()},
            "chi770_eigenvalue_multiplicities_on_23a": m,
            "permutation_characters": {"points": F["PERMCHAR_POINTS"], "duads": F["PERMCHAR_DUADS"],
                                       "heptads": F["PERMCHAR_HEPTADS"]},
            "duad_heptad_constituents": constituents,
            "stabilizers": F["STABILIZERS"],
            "rational_irreducible_degrees": F["RATIONAL_IRR_DEGREES"],
            "cycle_types": F["GCLASS"],
            "integral_isomorphic": iso,
            "local_separation_primes": local_sep,
            "frobenius_sign_counts": sign_counts,
        },
    }
    Path(args.out).write_text(json.dumps(out, indent=1, ensure_ascii=False))
    for r, cols in rows.items():
        print(f"{r:45s}", " | ".join(f"{c}: {v[0]}" for c, v in cols.items()))


if __name__ == "__main__":
    main()
