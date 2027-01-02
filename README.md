# The Mathieu group M23, its seven covers and the Golay code

Why does one of the seven covers with branch classes $(2A,23A,23B)$ have field of moduli $\mathbb Q$?
[Huang, Jackson, Lee, Poonen, Pries and Zhang (HJLPPZ)](https://arxiv.org/abs/2608.08538v2)
realized $M_{23}$ over $\mathbb Q$ and determined the Galois orbits of sizes **1 and 6**.
This repository studies what distinguishes the singleton and how the binary Golay code
controls the arithmetic of the degree-23 quotient.

| Start here | What to read |
|---|---|
| [Real structure and the Galois fixed point](refs/Janik_2026_achiral_fixed_point_2026-12-17.pdf) · [TeX](refs/Janik_2026_achiral_fixed_point_2026-12-17.tex) | December 18 revision. Sections 6–8 develop the real, local and geometric tests. Section 10 records the proof status. |
| [Golay-code manuscript](paper/golay_m23.pdf) · [TeX](paper/golay_m23.tex) | The Jacobian, Frobenius, lifts, resolvents and other passports. |
| [Lean theorem index](lean/README.md) · [Axiom audit](lean/M23/Audit.lean) | Formal statements, hypotheses and uses of compiled evaluation. |
| [Artin shadows](notes/M23_Artin_shadows.pdf) · [Shtuka reading](notes/M23_and_shtukas.pdf) | Tests of which arithmetic data distinguish the duad and heptad fields. |

## What distinguishes the rational cover?

**Over the reals.** Complex conjugation acts as $(2\;6)(3\;5)$ in the manuscript's
zero-based numbering. It fixes rows 0, 1 and 4. The published triple is row 1.
The [real Tate calculation](lean/M23/AchiralTate.lean) gives image dimensions
0, 1 and 0 respectively. This distinguishes row 1 for a chosen complex conjugation.

**At 23.** The [two-tail construction](notes/local-tail-count.md) starts from the
branch classes. For primitive jump $h=7,8$, the residue equation $b^{11-h}=1$
with $b\ne1$ gives five attachment positions $u=b^{-1}$. Lean identifies the
[generic tail actions](notes/tail-monodromy.md) with $M_{23}$. Under the
remaining geometric and framed lifting hypotheses, the lower bounds on
the multiplicities exhaust all seven covers without using the global
coefficient fields.

| Position | Lifts per position | Local degree over $\mathbb Q_{23}(\sqrt{-23})$ |
|---|---:|---:|
| Harmonic, $u=-1$ | 1 | 1 |
| Two primitive fourth roots | 1 | 2 |
| Two primitive third roots | 2 | 4 |

**Over the algebraic closure.** On the smooth genus-four quotient $X$, let $A,B$
be the totally ramified points and $\xi=[A-B]$ their difference of order 23.
The key question is whether $3\xi=[P-Q]$ for some points of $X$.
Under [Le Lay's marked model inputs](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/tree/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75),
Theorem 8.1 gives the full intersection as a set of geometric points.

| Cover | Elements of $\langle\xi\rangle$ in $X-X$ |
|---|---|
| Harmonic lift | $0,\pm\xi,\pm3\xi$ |
| Each of the other six | $0,\pm\xi$ |

[Specialization](notes/canonical-degeneration.md) and the [twisted canonical systems](notes/torsion-spectrum.md)
exclude extra differences on six covers. A [characteristic-zero calculation](scripts/achiral/witness.py)
on one identified model proves existence using two osculating sections with a common divisor of degree two.
The [incidence calculation](notes/osculating-incidence.md) also excludes common osculating zeros on the six.

Exchanging the marks negates $\xi$ and preserves the difference test. Every Galois
conjugate must therefore pass the same test. **Uniqueness forces fixedness**, even
though Galois can move the place above 23. This [descent argument](notes/conceptual-fixed-point.md)
explains fixedness conditional on the model inputs. The transitivity of the other six
comes separately from HJLPPZ.

## What Lean verifies

- The [passport](lean/M23/Passport.lean) and [mirror action](lean/M23/Achiral.lean)
  are kernel-checked. Interpreting the rows as Hurwitz points uses `Nielsen.HurwitzData`.
  The Tate image calculation takes the row-1 intersection dimension as an input checked in Python.
- [LocalTails](lean/M23/LocalTails.lean) proves the conditional count.
  [FramedLifts](lean/M23/FramedLifts.lean) constructs `PatchData` from framed lifts and
  marked reduction. The [central differential](lean/M23/CentralDatum.lean) and
  [boundary lifting](lean/M23/BoundaryLifting.lean) are formalized.
- [Affine patching](notes/wewers-affine-patching.md) constructs a finite algebra
  from the two local covers and a marked overlap. The coefficient-adic version
  lifts the boundary and recovers the pairs modulo every power of the coefficient
  parameter.
- [Two-tail covers](notes/wewers-tail-covers.md) give the degree-253 central
  and residual auxiliary covers for all five positions. Lean constructs the
  two pairs of degree-23 tame quotients, their 23-adic completions and a
  Galois lift at the perfected generic point. Lifting the full marked disk
  covers, matching the punctured boundaries and algebraizing remain open.
- [Generic monodromy](lean/M23/Monodromy/Result.lean) proves five-set
  preservation on the actual sheets, exhibits an element of order 5 and
  identifies the lifted action with $M_{23}$ for both pairs. A specified
  involution acts on the lifted roots. The [proof](notes/tail-monodromy.md)
  uses one compiled evaluation for four explicit labellings. It is
  independent of the older three-polynomial tensor test.
- [Inertia at infinity](notes/inertia-at-infinity.md) is the order-253
  normalizer of the wild subgroup in each geometric tail closure.
  Lean proves the lower jumps $7,8,14,15$ and upper jumps $7/11,8/11,14/11,15/11$
  by computing the action on the valuation ring.
- [The integral model and special map](notes/integral-special-map.md)
  use one complete DVR at all five positions. Lean constructs the marked
  target, normalizes the 22 wild sections and both completed node branches,
  and gives finite equivariant special-fibre charts with transition maps.
  [The work plan](THINGSTODO.md) separates this from the global auxiliary
  normalization, verification on the pointed curves and the framed lift.
- [FixedPoint](lean/M23/FixedPoint.lean) proves descent given the labelling, invariance,
  existence and exclusion hypotheses. The marked models, the passage from stable
  reduction to canonical models and the specialization proof remain outside Lean.
- [Geometric compatibility at 23](notes/geometric-compatibility.md) uses the published
  seven-point algebra. Lean constructs inertia and arithmetic Frobenius at a common
  prime, verifies their actions on the seven points and proves descent for the
  degree-one catalogue entry. Identifying the models with the covers and their
  recorded loops remains external. This calculation uses the known rational factor.
  The [geometric acceptance checklist](notes/geometric-acceptance.md) tests the square of
  Frobenius on all seven points and includes the four-cycle counterexample.

## Reproduce the fixed-point calculations

Run from the repository root with Python 3.11+ in a fresh virtual environment.
These checks use the files in this checkout. Keep Python assertions enabled.

```bash
python3 -m pip install sympy==1.14.0 -r scripts/tails/requirements.txt
python3 lean/gen/achiral_tate.py
python3 scripts/achiral/canonical.py
python3 scripts/achiral/incidence.py
python3 scripts/achiral/spectrum.py
python3 scripts/achiral/witness.py
python3 scripts/tails/equations.py
python3 scripts/tails/monodromy.py
```

The spectrum check runs 66 systems, including both signs. The monodromy test
uses three polynomial cases because jump 14 reduces to jump 7 by rescaling.

With [elan](https://lean-lang.org/install/) installed, build the pinned Lean 4.36.0
and Mathlib project in a subshell. The default build imports the audit.

```bash
(cd lean && lake exe cache get && lake build)
```

The audit tracks seven compiled evaluations. Five are census and class
computations. The others are the original tail tensor test and the
[four-tail moment check](lean/M23/Monodromy/Audit.lean).
Geometric hypotheses appear in theorem statements.

## Golay-code results

The status column describes the manuscript and computations. See the
[Lean index](lean/README.md) for the formalized parts of each result.

| | statement | status |
|---|---|---|
| A | For any degree 23 cover X -> P^1 with monodromy in M23, the even Golay code cuts out a Galois-stable Lagrangian W in Jac(X)[2]. The proof uses that the Golay code is perfect (unique coset leaders). | proved |
| B | For the HJLPPZ curve (genus 4), Galois acts on W = F_2^4 through all of GL_4(F_2) = A_8; End(Jac X) = Z; complex conjugation is a transvection on W; the cover has 15 lifts to 2^11:M23 with the same inertia classes, conjugate over Q. X has good reduction at 5, 7, 11 and every other prime of the table, so the A_8 field is unramified outside {2, 3, 23}. | computed, with a reduction certificate at each prime; reproduced independently in RustMath |
| C | Roots in Frobenius order at a prime of irreducibility carry one of exactly two Steiner systems (the two cyclic Golay codes). Certified p-adic labelling. J5(f1) = 524492, J5(f2) = 61916; degree 253 heptad resolvents; J5 of the regular family is n(t)/c23(t) with n an explicit integer quartic. | proved + computed, checked at independent primes |
| D | Duad and heptad stabilizers are Gassmann equivalent: arithmetically equivalent non-isomorphic fields of degree 253, and two genus 46 curves over Q with isogenous Jacobians, one with a rational point above t = 0 and one without. 253 is the smallest such index in M23. | proved (group theory) + verified on f1, f2 |
| E | The real roots of an M23-polynomial form a heptad. Of the three real covers in the Nielsen class, the rational one is the only one with disconnected real locus (2 ovals vs 1). | group theory + numerical check on F(T,V) |
| F | All 57 rational three-point class vectors of M23: exact Nielsen class sizes and real points. Every vector containing 8A has no real point; (2A,14A,14B) has 17 covers of genus 2, 3 real. | enumeration, checked against the character table |

The project studies the known realization. It claims no new regular M23-extension of Q(t).

## Relation to the research note

The checks for the [original research note](notes/M23_Golay_Invariants_Research_Note.tex) include
the code parameters and weight distribution, the Steiner counts 253/77/21/5, the
5313 five-subsets, the stabilizers of J5 and J7, the first non-symmetric
invariant in degree 5 (Molien series: 0,0,0,0,0,1,3,8,18,...), the genus
computations and the heptad resolvent. HJLPPZ settled the orbit question with the partition 1+6.
The note's own conclusion stands: covariants such as the gradient of J7 only
give Tschirnhaus transforms (the explicit transform for f2 is in
`data/tschirnhaus_f2.json`; its coefficients have a 125-digit denominator).
The project also extends the note to other passports through the 57-vector census in Result F.
The Golay manuscript keeps the note's material as Section 8 and puts the new
structural results first.

## Layout

```
m23golay/     library: permutations, Golay codes, M23 from the HJLPPZ generators,
              Nielsen class and real structure, mod 2 cohomology, p-adic labelling,
              point counting on F(T,V) = 0
scripts/      verification and data-generation scripts (see below)
data/         computed data (JSON): group facts, L-polynomials, resolvents, invariants
paper/        manuscript; tables are generated from data/ by scripts/make_tables.py
notes/        the original research note; M23_and_shtukas.tex (the shtuka reading);
              M23_Artin_shadows.tex (Artin motives as a test of the curve over F_1)
refs/         the achiral manuscript, including the December 18 revision
lean/         Lean proofs, compiled checks, generators and blueprint
tests/        fast regression tests
```

## Reproduce the Golay and Artin computations

Requirements: Python 3.11+, `numpy`, `python-flint`, `mpmath` (and `pytest`);
a LaTeX installation for the paper. Some scripts also require PARI/GP or GAP, as indicated below.

```bash
python3 -m pip install numpy python-flint mpmath pytest
```

```bash
scripts/fetch_external.sh
```

The second command clones the HJLPPZ data repository into `external/` (it is not
redistributed here). The regression suite skips tests that require missing external data or PARI/GP. Use `python3 -m pytest -q -rs` to see the reasons.

| command | what it does | time |
|---|---|---|
| `python3 -m pytest -q` | regression tests | 1 s |
| `python3 scripts/verify_group_theory.py` | all group-theoretic statements; writes `data/group_facts.json` | 10 s |
| `python3 scripts/verify_curve_model.py` | discriminant identity over Z; reduction certificate (singular points, delta sum 62, irreducibility) and both fibrations for p <= 31 | 1 min |
| `python3 scripts/zeta_X.py 79 4` | reduction certificate, exact counts and L-polynomials for p <= 79, mod 2 and mod 23 tests; writes `data/zeta_X.json` | about 30 min on 4 cores |
| `python3 scripts/crosscheck_rustmath.py 4 83 97 107` | recounts rows of RustMath's extended table (`data/rustmath_wpf_tables.json`) | about 40 min |
| `python3 scripts/zeta_L.py 43 2` | the same for the six covers over L at primes of degree one; reproduces the published counts 45 and 52 at 53; writes `data/zeta_L.json` | 15 min |
| `python3 scripts/verify_resolvents.py` | Gassmann patterns, irreducibility, real heptad for f1, f2 | 5 s |
| `python3 scripts/real_locus.py` | counts the ovals of X(R) from the equation | 15 s |
| `python3 scripts/golay_invariant_family.py` | J5 of the regular family; writes `data/J5_family.json` | 2 min |
| `python3 scripts/passports_23.py` | the six class vectors (C,23A,23B): sizes, real covers, ovals; writes `data/passports_C_23A_23B.json` | 2.5 min |
| `python3 scripts/passports_all.py` | all 57 rational three-point class vectors of M23: exact Nielsen class sizes and real points; writes `data/m23_three_point_nielsen.json` | 6 min |
| `python3 scripts/lifts_2_11_M23.py` | the fifteen lifts of the triple to 2^11:M23 in S_46; writes `data/lifts_2_11_M23.json` | 1 s |
| `python3 scripts/pg32_a8_model.py` | PG(3,2) spreads and the 8 letters of GL_4(2) = A_8; writes `data/pg32_a8_model.json` | 5 s |
| `python3 scripts/a8_frobenius_predictions.py` | the 14 classes of GL_4(2) = A_8 and, for every counted prime, the cycle types allowed for Frobenius in the A8 field and the order of Frobenius on Jac(X)[2] where it is decided; writes `data/a8_frobenius_predictions.json` | 5 s |
| `python3 scripts/jac2_frobenius_orbits.py` | linear algebra over F_2 for the image of Galois on Jac(X)[2] and the Frobenius orbits on the 120 tritangent planes | 5 s |
| `python3 scripts/golay_trace_formula.py` | trace formula for the Golay local system at the 28 good primes 5 <= p <= 127: p-adic Steiner labelling of 855 fibres (PARI for the roots), 13 parameter-free checks and 15 decisions between Q_p and its reverse; writes `data/golay_trace_formula.json` | 5 min on 4 cores |
| `python3 scripts/shtuka_checks.py` | finite checks for `notes/M23_and_shtukas.tex`: local terms of the trace formula, Galois orbits 1+30+280+960+1024 on the Lagrangians of Jac(X)[2], complex conjugation and the 16 real tritangent planes, subgroups with two generators that separate duads from heptads | 5 s |
| `python3 scripts/gassmann_local.py` | factors the duad and heptad resolvents of f1, f2 over Q_p at the ramified primes (PARI): the two fields of degree 253 differ at p = 2 and nowhere else; writes `data/gassmann_local.json` | 17 min |
| `gap -q scripts/gap/m23_parabolic_ranks.g < /dev/null` | ranks of the Galois representations H^1(P^1, j_* V) for the 17 characters of M23 and for the 2-modular modules 11, 44, 120 | 1 min |
| `python3 scripts/make_tables.py` | regenerates `paper/tables/*.tex` | instant |
| `python3 scripts/integral_gassmann.py` | the duad and heptad permutation lattices over Z_l: the determinant of every equivariant map, isomorphism exactly for l ≠ 2, 3, one map invertible over Z[1/6], the Golay witness at 2; writes `data/integral_gassmann.json` | 10 s |
| `python3 scripts/artin_entropy.py` | decomposition and inertia groups of f1, f2 at 2, 3, 7, 23 as subgroups of M23 (PARI and GAP), the primes [e, f] of the duad and heptad fields, entropies of the local chains; writes `data/artin_entropy.json` | 10 s |
| `python3 scripts/artin_ldata.py` | Artin L-data of f1, f2 for the 17 irreducible characters of M23: conductors from the ramification filtration and Euler factors at the ramified primes (GAP), gamma factors, root numbers of the orthogonal characters, and the class of Frobenius at the primes below 1000, with the pairs 7A/7B, 11A/11B, 14A/14B, 15A/15B, 23A/23B decided by the p-adic Steiner labelling (PARI); writes `data/artin_ldata.json` | 1 min on 4 cores |
| `python3 scripts/trace_formula_motives.py` | the traces of Frobenius on H^1(P^1, j_* V_chi) for the 16 nontrivial irreducible characters of M23 at the 28 good primes 5 <= p <= 127, by the trace formula over the fibres of the cover (PARI for the p-adic roots); checked against the point counts of X, the Frobenius classes of f1 and f2, and fibres next to the branch points; writes `data/trace_formula_motives.json` | 13 min on 4 cores |
| `python3 scripts/tritangent_planes.py` | the 120 tritangent planes of the canonical model of X modulo p = 47, 59, 71, 73, 101 (msolve), the permutation by Frobenius, Jac(X)[2] with its Weil pairing rebuilt from syzygetic triples of planes, the characteristic polynomial of Frobenius on it and the Frobenius-stable Lagrangians; writes `data/tritangent_planes.json`. Needs `msolve` and `sympy` | 4 min |
| `python3 scripts/a8_field.py` | polynomials of degree 15 and 8 for the A_8 field K_W: 59-adic and 71-adic lifts of the tritangent planes in both conjugate models, the 15 traces attached to the sets of planes, rational reconstruction, the octic resolvent (GAP), and the checks against the predictions (PARI); writes `data/a8_field.json`. Needs `msolve`, `gap`, `gp`, `sympy` | 4 min |
| `python3 scripts/a8_subfields.py` | properties of the octic that do not depend on how it was found: Galois group A_8 (square discriminant, cycle types 1 7, 3 5, 1^3 5 and Jordan's theorem), the resolvent of degree 30 of the 30 Steiner systems S(3,4,8) on its roots, whose two factors give the two subfields of degree 15 (one is the field of the 15 sets of planes, the other is new), and the decomposition of 2, 3, 23; writes `data/a8_subfields.json`. Needs `gp` | 1 s |
| `python3 scripts/a8_functional_equation.py` | numerical check of the Dirichlet coefficients, bad Euler factors and conductor of the Artin L-function of degree 7 of K_W (conductor 2^20 3^4 23^6) against its functional equation: the theta identity with 2.6 * 10^8 Dirichlet coefficients from the factorization of the octic modulo 14 million primes (PARI), and two controls that must fail; writes `data/a8_functional_equation.json`. Needs `gp`, 6 GB of memory | 10 min on 4 cores |
| `python3 scripts/shadow_matrix.py` | the shadow test matrix of `notes/M23_Artin_shadows.tex` from the character table (GAP) and the files above; writes `data/shadow_matrix.json` | 5 s |
| `python3 scripts/verify_artin_note.py` and `gap -q scripts/gap/verify_integral.g` | independent checks of `notes/M23_Artin_shadows.tex`: every number of the note recomputed from the data files, and the integral theorem with GAP's own M23 and the MeatAxe | 40 s |

The degree 253 resolvents in `data/golay_resolvents.json` are produced by
`m23golay.arith.heptad_resolvent` and `duad_resolvent` (about 15 s each).

## The shtuka reading

`notes/M23_and_shtukas.tex` (PDF next to it) reads the results through the framework of the
author's note on absolute shtukas. The cover is one representation of the fundamental group of
the arithmetic surface P^1 minus the branch divisor over Z[1/N]; its restrictions to the complex
points, to the fibres over F_p and to sections give the three columns of Weil's dictionary. What
is new there, with code:

- A trace formula with F_2 coefficients: the coefficient of x in the characteristic polynomial
  of Frobenius on W is the sum over P^1(F_p) of the traces of Frobenius on the even Golay code
  of the fibres. It passes at the 13 primes where the point counts allow a test, and at 15
  primes it decides which of Q_p and its reverse belongs to W (for example (x+1)(x^3+x+1) at
  p = 5, 7, 13, 17, 19, 73, 127 and (x+1)(x^3+x^2+1) at 29, 37, 47, 83). The orientation in the
  second statement rests on conventions and has no independent numerical test yet.
- The Galois orbits on the 2295 Lagrangians of Jac(X)[2] (the Hecke orbit at 2) have sizes
  1, 30, 280, 960, 1024.
- Complex conjugation: 16 real tritangent planes; the octic field of the A8 field is totally
  complex.
- For f1 the heptad field of degree 253 has a prime of degree one above 2 and the duad field
  has none, although the two fields have the same zeta function.
- The 22-dimensional representation of M23 is reducible modulo 2 and 23 only; these two primes
  account for W and for the rational 23-torsion class of the twisted Jacobian.

The [shtuka note](notes/M23_and_shtukas.tex) develops these calculations separately.

## Artin L-functions of the two M23-fields

`data/artin_ldata.json` (from `scripts/artin_ldata.py`, read with `m23golay/ldata.py`) holds what
defines L(s, chi) for the 17 irreducible characters of M23 and the splitting fields of f1 and f2.
The plan and the two further steps are in [notes/l-functions-work-plan.md](notes/l-functions-work-plan.md).

- At each wild prime the ramification filtration has one break: 5 and 4 for f1 at 2 and 23,
  23 and 1 for f2 at 2 and 23. The conductor of the character of degree 22 is the discriminant of
  the stem field, 2^36 3^18 23^30 for f1 and 2^44 7^8 23^24 for f2. The largest conductor, for
  the character of degree 2024 of f1, is 2^4374 3^1770 23^2720.
- The Euler factors at the ramified primes are determined, except for the two characters of
  degree 990 for f2 at 7, where two complex conjugate candidates remain.
- The gamma factor of chi is Gamma_R(s)^a Gamma_R(s+1)^b with a, b = (chi(1) ± chi(2A))/2. The root
  number is +1 for the seven orthogonal characters and is not computed for the five complex pairs.
- The class of Frobenius is listed for the 165 unramified primes below 1000. The decisions
  between 23A and 23B agree with `data/frobenius_signs.json`.

These L-functions have meromorphic continuation and a functional equation by Brauer's theorem.
No numerical check of the functional equation is made: the conductors are at least 10^52.

## Trace-formula motives

For an irreducible character chi ≠ 1 of M23 the cover gives a local system V_chi on P^1 minus the
three branch points, and M_chi = H^1(P^1, j_* V_chi) is a motive of weight 1 whose rank is
chi(1) - dim V^{g1} - 2 dim V^{g2}: 8 for the character of degree 22, where M_chi = H^1(X), then
22, 22, 84, 90, 90, 90, 98, 326, 326, 372, 372, 416, 416, 414, 832 in the order of the character
table. `data/trace_formula_motives.json` (from `scripts/trace_formula_motives.py`) lists

    a_p(chi) = - sum over x in P^1(F_p) of tr(Frob_x | V_chi^{I_x})

for all 16 characters at the 28 good primes 5 ≤ p ≤ 127, with the class of Frobenius in every
fibre. The local terms at the branch points come from the centralizer of g1 and from the
normalizer of the group generated by g2; at 0 a Frobenius of order 7 is placed in 7A or 7B by the
Fano plane on the seven unramified points.

- The character of degree 22 gives a_p = p + 1 - #X(F_p) at all 28 primes, against
  `data/zeta_X.json` and `data/rustmath_wpf_tables.json`.
- The fibres over t = 2 and t = -3703/947 have the Frobenius classes found for f1 and f2 in
  `data/artin_ldata.json`: 55 agreements, 40 of them in classes that share their cycle type
  with another class.
- The rules at the branch points are tested on fibres that are unramified at p and reduce to a
  branch fibre: t = p^2 at all 28 primes and at eight further primes where Frobenius has order 7
  at 0 (both orientations of the Fano plane occur among them), and t = sqrt(-23) + p^23 at the
  nine primes where the branch points are rational and p is not 1 mod 23.
- The Weil bound holds with room: |a_p| is at most 0.2 rank sqrt(p) in the table.

These are first coefficients of Euler factors. A full factor of M_chi needs the traces over
F_{p^k} up to half the rank, and the conductors are not computed, so no L-function of M_chi is
assembled yet.

## Tritangent planes and the A_8 field

The canonical model of X lies on a smooth quadric, so its 120 odd theta characteristics are the
120 tritangent planes. `scripts/tritangent_planes.py` computes them modulo five primes from the
canonical model of Le Lay's data (as used in `scripts/achiral/witness.py`) and rebuilds
Jac(X)[2] from them: three planes are syzygetic exactly when their nine contact points lie on a
form of bidegree (2, 2), and these relations give the Weil pairing.

- The model has #X(F_p) points at every prime tested, for both square roots of -23. This is a
  check that the canonical model belongs to the curve of HJLPPZ.
- There are 120 planes, the pairing has rank 8, and the planes are the zeros of an odd quadratic
  form, as they must be.
- The characteristic polynomial of Frobenius on Jac(X)[2], computed from its action on the
  planes, is the L-polynomial of X modulo 2 at all five primes.
- At p = 59 and 71 Frobenius stabilizes exactly one Lagrangian. It carries the characteristic
  polynomial that the trace formula gives for the Golay Lagrangian W, and Frobenius permutes its
  15 sets of 8 planes with cycle type 5^3, as predicted in `data/a8_frobenius_predictions.json`.

**A polynomial for the A_8 field.** `scripts/a8_field.py` lifts the planes p-adically and
reconstructs the action of Galois on the 15 sets of planes of the Golay Lagrangian
(`data/a8_field.json`). The field K_W of Result B is the splitting field of

    x^8 + 8 x^6 - 128 x^5 + 672 x^4 - 1088 x^3 + 576 x^2 + 256 x + 4480,

with Galois group A_8 (PARI), field discriminant 2^20 3^4 23^6 and no real root. The action on
the 15 sets of planes is given by

    x^15 - 3 x^14 - 51 x^13 + 81 x^12 + 761 x^11 - 977 x^10 - 2764 x^9 + 14010 x^8 - 2917 x^7
      - 109705 x^6 - 69433 x^5 + 102979 x^4 + 38687 x^3 - 51479 x^2 - 9144 x + 8010,

with field discriminant 2^28 3^4 23^14 and 7 real roots (complex conjugation is a transvection).

- The computations at 59 and at 71 give the same polynomials. The rational coefficients have at
  most 283 bits, recovered from residues of more than 2200 bits.
- Both polynomials have the factorization types predicted in
  `data/a8_frobenius_predictions.json` at all 29 primes of that table.
- K_W is ramified at 3. Hence Jac(X)[2] is ramified at 3 and X cannot have good reduction at 3.
  This answers the question asked with Question "A_8" of the manuscript, with the same status
  as the polynomials.
- The discriminant exponents determine the tame inertia groups: at 3 (exponents 4 and 4) inertia
  has order 2 and is generated by a transvection of W, like complex conjugation; at 23
  (exponents 6 and 14) it is cyclic of order 15. At 2 the ramification is wild.
- Status: computed from p-adic approximations, with the checks above; not proved. The
  identification with K_W uses that the Golay Lagrangian is the only Lagrangian stable under
  Frobenius at 59 and at 71. What is missing is a bound for the height of the polynomial that
  is reconstructed: if it differed from the one found, one of its coefficients would have more
  than 4300 bits.

**What is proved about the polynomials.** `scripts/a8_subfields.py` checks statements that do
not depend on the p-adic computation (`data/a8_subfields.json`):

- The octic has Galois group A_8: its discriminant 2^62 3^4 23^6 1327^2 is a square, the types
  1 7 (p = 5) and 3 5 (p = 11) make it irreducible, and a primitive group of degree 8 with a
  5-cycle (p = 59) contains A_8.
- The polynomial of degree 15 above defines a subfield of the splitting field of the octic. The
  30 Steiner systems S(3,4,8) on the eight roots give a resolvent of degree 30 with two factors
  of degree 15; one of them defines the same field as the polynomial above.
- The other factor defines the second subfield of degree 15, the field of a nonzero element of
  W, over which the fifteen covers with group 2^11:M23 are defined:

      x^15 - 3 x^14 - 74 x^13 + 564 x^12 - 642 x^11 - 7532 x^10 + 33415 x^9 - 38361 x^8
        - 65247 x^7 + 194125 x^6 - 69962 x^5 - 181692 x^4 + 126110 x^3 + 37324 x^2 - 23289 x + 13599.

  The two fields are arithmetically equivalent and not isomorphic: above 3 there is one
  ramified prime in the first and there are three in the second.
- Decomposition groups: at 3, Z/2 x Z/4 with inertia of order 2; at 23, order 60 with inertia
  of order 15.

The manuscript states this as Proposition 4.11 (proved), Computation 4.12 (the identification
with K_W, not proved) and Corollary 4.13 (the consequences, conditional).

**Its L-function.** Let L(s) be the Artin L-function of the representation of degree 7 of A_8,
so that the Dedekind zeta function of the octic field is zeta(s) L(s). Its conductor is
N = 2^20 3^4 23^6 (about 1.3 * 10^16), its gamma factor is Gamma_R(s)^3 Gamma_R(s+1)^4, and it
satisfies Lambda(s) = Lambda(1 - s). This functional equation is a theorem: it is the quotient
of Hecke's functional equation for the zeta function of the octic field by Riemann's.
`scripts/a8_functional_equation.py` uses it as a check of the computed data, through the
identity Theta(1/t) = t Theta(t) for the theta series Theta(t) = sum a_n k(n t / sqrt(N)),
summed over n ≤ 2.6 * 10^8 (`data/a8_functional_equation.json`):

| t | Theta(1/t) | t Theta(t) | relative difference |
|---|---|---|---|
| 1.1 | 744.7025258552 | 744.7025258692 | 2 * 10^-11 |
| 1.25 | 794.4064977346 | 794.4064978151 | 1 * 10^-10 |

With the Euler factor at 3 replaced by 1 the two sides differ by 4 * 10^-3, and with the
conductor divided by 9 by 8 * 10^-3. So the agreement confirms the Dirichlet coefficients, the
conductor and the Euler factors at 2, 3 and 23 of the octic field, and it is the first
L-function of the project evaluated beyond the half-plane of convergence.

It is no evidence for the Artin conjecture, which says that L is entire. The identity holds
exactly only if L is entire, but a pole of L at a zero of zeta would change it by roughly 10^-31
of its size, because the gamma factor decays like exp(-7 pi |t| / 4) and the first zero is at
height 14.1. A precision of 10^-10 cannot see that.

## Artin motives and the curve over F_1

`notes/M23_Artin_shadows.tex` (PDF next to it) tests candidate definitions of Spec Z over F_1
on the Artin motives of M23:

- The duad and heptad permutation lattices are isomorphic over Z_l exactly for l ≠ 2, 3; the
  determinant of a A0 + b A1 + c A2 is 2^263 3^126 |120a+112b+21c| |-5a+3b+2c|^22 |a-2b+c|^230,
  and A0 + A1 - 11 A2 is an isomorphism over Z[1/6]. Over F_2 the non-isomorphism is proved in
  Lean (`lean/M23/DuadHeptadF2.lean`).
- The Artin note proves full faithfulness for rational maps of de Rham realizations
  commuting with crystalline Frobenius at primes whose classes normally generate the
  finite Galois group. For M23, one unramified prime that does not split completely
  suffices. This uses Frobenius operators on the realization, beyond their characteristic polynomials.
- The shadow test matrix: Hodge data, cycle types and Euler factors over Q separate none of
  23A/23B, duads/heptads and the seven covers; the decomposition groups at 2, the lattices at
  2 and 3 and the G-set do.
- Decomposition and inertia groups at the ramified primes as subgroups of M23, and the entropies
  they define: these differ for the two fields at 2 and nowhere else.

## Handoff to RustMath

`docs/RUSTMATH_HANDOFF.md` specifies three work packages for the RustMath project, with
reference values: the Frobenius table, the three-point class vectors of M23 (Phase 6 of the
research note), and a pipeline for the explicit A8 field through tritangent planes.
`docs/RUSTMATH_REQUESTS.md` (2026-11-16) is the follow-up: changes wanted in what RustMath has
built and facts found since the handoff. The point counts at 17 and 73 show that the image of Galois on
Jac(X)[2] is the full stabilizer of W in Sp_8(F_2), a group 2^10:A_8.

## Sources checked

The Golay manuscript's attributions were checked against Le Lay, *Arithmetic and geometry of an M23
Hurwitz scheme* (2026), and Zarhin's two papers on hyperelliptic Jacobians. Overlaps with Le Lay
(the two cyclic Steiner systems, the Fano plane of the fibre above 0, the real points of that
fibre) are now attributed in the paper, and his numbering of the seven covers is in the class
table. `scripts/gap/` holds the GAP cross-checks.

## Branches

`main` is the stable branch, and the one other repositories should reference. Changes are reviewed on topic branches and merged by pull request.

## Conventions

The Python code and manuscripts use the right action of HJLPPZ (`x^(gh) = (x^g)^h`), with their
published `g1, g2, g3` and `g1 g2 g3 = 1`; 23A and 23B are the classes of `g2`
and `g3`. Lean composes permutations right to left, with inversion relating the conventions. The two cyclic Golay codes are generated by
`z^11+z^9+z^7+z^6+z^5+z+1` (sign +) and its reciprocal (sign -); in this
normalization 23A has sign - and 23B has sign +.
