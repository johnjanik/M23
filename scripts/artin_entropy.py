"""Local Galois data of the M23-polynomials f1, f2 and the entropies they define.

For a transitive G-set X (uniform measure) and a prime p, the decomposition and inertia groups
D, I of a prime above p give a chain of partitions of X:

    points  ->  I-orbits  ->  D-orbits,

released at the times 1 (the inertia step) and f log p (the step that merges the f inertia
orbits of a D-orbit; f is the residue degree of the corresponding prime).  In the entropy
calculus of the shtuka manuscripts (profile h(t) = entropy still present at time t), the chain
has squared norm

    ||x_p||^2 = sum over jumps of t^2 * (entropy lost at t)
              = (1/n) sum_P f_P e_P log e_P  +  sum_P (f_P log p)^2 (e_P f_P / n) log f_P,

the sum over the primes P of the field of X above p.  At an unramified prime the chain is the
cycle partition of Frobenius.

This script
  1. decomposes 2, 3, 7, 23 in the stem fields of f1 and f2 (PARI: e, f and v_p(disc));
  2. finds D and I as subgroups of M23 at each ramified prime (GAP, scripts/gap/local_groups.g),
     from the stem field and the local degrees of data/gassmann_local.json; at p = 23 the two
     admissible inertia groups are told apart by the discriminant (conductor formula);
  3. computes the entropy profiles on points, duads and heptads at every ramified prime, and the
     Chebotarev averages of the Frobenius entropies over the classes of M23.
Writes data/artin_entropy.json.  Needs `gp` (PARI/GP >= 2.15) and `gap` (>= 4.12, with the
packages ctbllib and tomlib) on PATH.  About 10 seconds.
"""
import argparse
import json
import math
import re
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PRIMES = (2, 3, 7, 23)


def run_gp(program: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".gp", delete=False) as fh:
        fh.write("default(parisizemax, 2000000000);\n" + program + "\nquit;\n")
    r = subprocess.run(["gp", "-q", "-f", fh.name], capture_output=True, text=True, timeout=3600)
    return r.stdout


def run_gap(*files: str) -> str:
    r = subprocess.run(["gap", "-q", *files], capture_output=True, text=True, timeout=3600)
    return r.stdout


def gap_list(s: str):
    """Parse a GAP list of integers, strings and nested lists into Python."""
    s = s.replace("[ ]", "[]")
    return json.loads(re.sub(r"\s+", " ", s))


def stem_data(resolvents):
    prog = []
    for name in ("f1", "f2"):
        f = resolvents[name]["f"]
        prog.append(f"{name} = Polrev([{','.join(map(str, f))}]);")
        for p in PRIMES:
            prog.append(f'nf = nfinit([{name}, [{p}]]); P = idealprimedec(nf, {p}); '
                        f'print("{name} {p} ", vecsort(apply(q -> [q.e, q.f], P)), " ", valuation(nf.disc, {p}));')
    out = {}
    for line in run_gp("\n".join(prog)).splitlines():
        name, p, ef, v = re.match(r"(f\d) (\d+) (\[.*\]) (\d+)$", line.strip()).groups()
        out.setdefault(name, {})[p] = {"stem_ef": json.loads(ef), "v_p_disc_stem": int(v)}
    return out


def entropy(sizes, n):
    return -sum(s / n * math.log(s / n) for s in sizes)


def chain(ef, p, n):
    """Profile of the chain points -> I-orbits -> D-orbits for the primes [e, f]."""
    h0 = math.log(n)
    h_inertia = entropy([e for e, f in ef for _ in range(f)], n)
    h_decomp = entropy([e * f for e, f in ef], n)
    norm2 = sum(f * e * math.log(e) for e, f in ef) / n \
        + sum((f * math.log(p)) ** 2 * (e * f / n) * math.log(f) for e, f in ef)
    return {"H_points": h0, "H_inertia_orbits": h_inertia, "H_decomposition_orbits": h_decomp,
            "lost_at_inertia": h0 - h_inertia, "lost_at_decomposition": h_inertia - h_decomp,
            "norm2": norm2, "number_of_primes": len(ef), "number_of_inertia_orbits": sum(f for e, f in ef)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default=str(ROOT / "data" / "artin_entropy.json"))
    args = ap.parse_args()
    res = json.loads((ROOT / "data" / "golay_resolvents.json").read_text())
    loc = json.loads((ROOT / "data" / "gassmann_local.json").read_text())["fields"]

    # 1. stem fields
    stem = stem_data(res)

    # 2. decomposition and inertia groups at the ramified primes
    targets, keys = [], []
    for name in ("f1", "f2"):
        for p in map(str, PRIMES):
            ef = stem[name][p]["stem_ef"]
            if all(e == 1 for e, f in ef):
                continue
            L = loc[name][p]
            targets.append(f'rec(name := "{name}", p := {p}, stem := {ef}, duads := {L["duad"]}, heptads := {L["heptad"]})')
            keys.append((name, p))
    tfile = Path(tempfile.mkdtemp()) / "targets.g"
    tfile.write_text("TARGETS := [\n" + ",\n".join(targets) + "];\n")
    local = {}
    for line in run_gap(str(tfile), str(ROOT / "scripts" / "gap" / "local_groups.g")).splitlines():
        if not line.startswith("LOCAL\t"):
            continue
        _, name, p, ncand, results = line.split("\t")
        local[(name, p)] = gap_list(results)

    # p = 23: D = 23:11 is forced; the inertia group is 23:11 or 23.  The conductor of the
    # permutation character on points is v_23(disc) = 22 + 22 b |G_1|/|G_0| (G_1 = 23, break b),
    # which is 22 + 2b for I = 23:11 and 22(1 + b) for I = 23.
    def admissible_23(name, I_order):
        v = stem[name]["23"]["v_p_disc_stem"]
        if I_order == 253:
            return (v - 22) % 2 == 0 and (v - 22) // 2 >= 1 and math.gcd((v - 22) // 2, 11) == 1
        return (v - 22) % 22 == 0 and (v - 22) // 22 >= 1

    fields = {}
    for name in ("f1", "f2"):
        fields[name] = {}
        for p in map(str, PRIMES):
            entry = dict(stem[name][p])
            if (name, p) in local:
                cands = local[(name, p)]
                if p == "23":
                    for c in cands:
                        c.append(admissible_23(name, c[2]))
                    cands = [c for c in cands if c[-1]]
                    entry["break_23"] = (stem[name]["23"]["v_p_disc_stem"] - 22) // 2
                assert len(cands) == 1, (name, p, cands)
                tom, dord, iord, dstr, istr, ef_duads, ef_heptads = cands[0][:7]
                ef_points = sorted(entry["stem_ef"])
                entry.update({
                    "ramified": True, "tom_class": tom, "D_order": dord, "I_order": iord,
                    "D": dstr, "I": istr,
                    "ef_points": ef_points, "ef_duads": ef_duads, "ef_heptads": ef_heptads,
                    "entropy": {"points": chain(ef_points, int(p), 23),
                                "duads": chain(ef_duads, int(p), 253),
                                "heptads": chain(ef_heptads, int(p), 253)},
                })
                entry["duads_heptads_same_ef"] = sorted(ef_duads) == sorted(ef_heptads)
                entry["duads_heptads_same_norm2"] = math.isclose(
                    entry["entropy"]["duads"]["norm2"], entry["entropy"]["heptads"]["norm2"], rel_tol=1e-12)
            else:
                entry["ramified"] = False
            fields[name][p] = entry

    # 3. Chebotarev averages of the Frobenius entropy, from the cycle types of every class
    gap_out = run_gap(str(ROOT / "scripts" / "gap" / "artin_shadows.g"))
    classes = []
    for line in gap_out.splitlines():
        if line.startswith("GCLASS\t"):
            order, cent, pts, du, he = gap_list(line.split("\t")[1])
            classes.append({"order": order, "centralizer": cent, "points": pts,
                            "duads": du, "heptads": he})
    G = 10200960
    avg = {}
    for X, n in (("points", 23), ("duads", 253), ("heptads", 253)):
        tot = Fraction(0)
        val = 0.0
        for c in classes:
            sizes = c[X] if X == "points" else [l for l, m in c[X] for _ in range(m)]
            w = Fraction(G // c["centralizer"], G)
            tot += w
            val += float(w) * entropy(sizes, n)
        assert tot == 1
        avg[X] = val
    out = {
        "description": "Decomposition and inertia groups of f1, f2 at 2, 3, 7, 23 as subgroups of M23, "
                       "the primes [e, f] of the stem field and of the duad and heptad fields, and the "
                       "entropy of the chain points -> inertia orbits (time 1) -> decomposition orbits "
                       "(time f log p); Chebotarev averages of the Frobenius cycle entropy.",
        "fields": fields,
        "chebotarev_average_frobenius_entropy": avg,
        "classes": classes,
    }
    Path(args.out).write_text(json.dumps(out, indent=1))
    for name in ("f1", "f2"):
        for p, e in fields[name].items():
            if e["ramified"]:
                print(f"{name} p={p}: D={e['D']} ({e['D_order']}), I={e['I']} ({e['I_order']}), "
                      f"same e,f on duads/heptads: {e['duads_heptads_same_ef']}, "
                      f"norm2 duads {e['entropy']['duads']['norm2']:.6f} heptads {e['entropy']['heptads']['norm2']:.6f}")
            else:
                print(f"{name} p={p}: unramified, Frobenius cycle type {[f for _, f in e['stem_ef']]}")
    print("Chebotarev average Frobenius entropy:", {k: round(v, 6) for k, v in avg.items()})


if __name__ == "__main__":
    main()
