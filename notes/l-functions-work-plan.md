# L-functions attached to the M23 realization

## Question and starting point

Huang, Jackson, Lee, Poonen, Pries and Zhang realized M23 over Q. Which Galois
representations does that realization give, and which of their L-functions can
be written down, with every local factor, from data in this repository?

There are three representations, and each gives a different kind of L-function.

| | Representation | L-function | Local data we have |
|---|---|---|---|
| 1 | G_Q -> M23 from the splitting field of f1 or f2, composed with the 17 irreducible characters | Artin, degrees 1 to 2024 | cycle types of Frobenius, the 23A/23B decision (`data/frobenius_signs.json`), decomposition and inertia groups (`data/artin_entropy.json`) |
| 2 | H^1 of the genus 4 curve X, and H^1(P^1, j_* V) for the other characters | Hasse-Weil, degree 8 for X | L-polynomials at 19 primes (`data/zeta_X.json`), counts to 107 (`data/rustmath_wpf_tables.json`) |
| 3 | G_Q -> GL_4(F_2) = A_8 on the Golay Lagrangian W | Artin for A_8, degree 7 from the octic field | Frobenius predictions (`data/a8_frobenius_predictions.json`), no polynomial |

A scratch calculation on 31 December gave the Artin conductors of all 17
characters for f1 and f2. The 22-dimensional character has conductor
2^36 3^18 23^30 for f1 and 2^44 7^8 23^24 for f2, the discriminants of the stem
fields. Step 1 turns that calculation into a reproducible script and data file.

Limits that hold throughout:

* Meromorphic continuation and the functional equation of an Artin L-function
  are theorems (Brauer). Holomorphy is Artin's conjecture and is open for M23.
* A numerical check of a functional equation needs about sqrt(N) Dirichlet
  coefficients. For the M23 fields N is at least 10^52, so no such check is
  planned in step 1. Step 3 is the only place where one is within reach.
* The names A and B of two classes with the same cycle type are a convention.
  The table automorphisms of M23 exchange 7A with 7B together with 14A and 14B,
  and exchange 11A/11B, 15A/15B, 23A/23B independently. Every statement must be
  invariant under these, or must state the convention it uses.

## 1. Artin L-data for f1 and f2

Deliverables: `scripts/artin_ldata.py`, `scripts/gap/artin_ldata.g`,
`data/artin_ldata.json`, tests in `tests/`.

For each of f1, f2 and each irreducible character chi:

* **Conductor.** At a ramified prime take I and its Sylow p-subgroup P from
  `data/artin_entropy.json`. Check in GAP that no proper nontrivial subgroup of
  P is normal in I, so that the ramification filtration has one break b. Solve
  for b from v_p of the stem discriminant. Then
  f_p(chi) = codim V^I + b |P|/|I| codim V^P.
* **Bad Euler factor.** The characteristic polynomial of Frobenius on V^I, from
  the action of D/I. Use the generators of D/I that act on tame inertia as
  x -> x^p. Record whether the factor depends on the choice of generator.
* **Gamma factor.** Complex conjugation is in 2A (seven real roots):
  Gamma_R(s)^a Gamma_R(s+1)^b with a, b = (chi(1) +- chi(2A))/2.
* **Root number.** +1 for the seven orthogonal characters (Froehlich and
  Queyrut). Left open for the five complex pairs.
* **Good Euler factors.** The class of Frobenius at every unramified prime
  below a bound. The cycle type of f mod p settles twelve classes. For the
  cycle types of 7, 11, 14, 15 and 23 use the p-adic Steiner labelling of
  `scripts/golay_trace_formula.py` with the known value of J5(f).

Checks:

* Every conductor exponent is an integer (Artin). There are 17 x 6 cases.
* chi_22 reproduces v_p of the stem discriminant at every ramified prime.
* 1 + chi_22 + chi_230 is the permutation character on duads and on heptads.
  Its conductor exponent at a tame prime must equal sum f (e - 1) over the
  primes of the fields of degree 253 (`data/artin_entropy.json`).
* The 23A/23B decisions agree with `data/frobenius_signs.json` up to one global
  exchange.
* A class of order 14 squares into the class of order 7 with the same letter.
* The observed class frequencies are compared with |C|/|M23|.

Status, 31 December: done, with `m23golay/ldata.py` to read the file and
`tests/test_artin_ldata.py` for the checks above. The bound is 1000 (165
unramified primes for each field). Two items remain open.

* For f2 at 7 the group D/I is cyclic of order 7 and I has order 2. The two
  characters of degree 990 take irrational values on D, and their Euler factors
  at 7 depend on whether Frobenius lies in 7A or 7B. Deciding that needs the
  roots of f2 in a ramified extension of Q_7. Both candidates are recorded. The
  characters of degree 45 also take irrational values on D, but their inertia
  invariants are three copies of the regular representation of D/I, so their
  factor is determined.
* The root numbers of the five complex pairs.

A further check that was not made: the discriminants of the two fields of
degree 253 at the wild primes would test the breaks independently of the stem
field.

## 2. Trace-formula motives

For an irreducible character chi with H^0 = H^2 = 0, the trace of Frobenius on
H^1(P^1, j_* V_chi) at a good prime p is

    a_p(chi) = - sum over t in P^1(F_p) of tr(Frob_t | V_chi^{I_t}).

* chi_22 gives H^1(X). Test a_p against `data/zeta_X.json` at every prime of
  the table. The test has no free parameter.
* Compute a_p for chi_230, chi_231, chi_253, chi_1035, chi_2024 from the same
  fibre factorizations. Ranks come from `scripts/gap/m23_parabolic_ranks.g`.
  Check the Weil bound |a_p| <= rank * sqrt(p).
* The five complex pairs need the class of Frobenius in every fibre. Reuse the
  labelling of `scripts/golay_trace_formula.py`, which already treats 855
  fibres at 28 primes.
* State the local terms at t = 0 and at the two conjugate branch points from
  the inertia invariants, as the Golay trace formula does over F_2.
* Only the first coefficient of each Euler factor is cheap. Full factors need
  traces over F_{p^k} up to half the rank.

For X itself the open items are the conductor and the Euler factors at 2, 3
and 23. The exponent at 23 is at most 8 because the reduction is tame there.

Status, 31 December: `scripts/trace_formula_motives.py` writes
`data/trace_formula_motives.json` with a_p(chi) for all 16 nontrivial characters
at the 28 good primes up to 127; `tests/test_trace_formula_motives.py` holds the
checks. What was done beyond the list above:

* The term at 0 is (chi(s) + chi(s g1))/2 for s in the centralizer of g1. The
  class of s modulo g1 is read from the cycle types of Frobenius on the seven
  unramified and the eight ramified points; the eleven classes of the quotient
  are separated by these, with one exception. When Frobenius has order 7 the
  class 7A or 7B is decided by the Fano plane on the seven points, through an
  integer invariant of the polynomial of degree 7.
* The term at sqrt(-23) is chi(s) for the element s of the normalizer of the
  inertia group with s g2 s^-1 = g2^p; its class 11A or 11B depends on p mod 23.
* Both rules are tested on fibres that are unramified at p and reduce to a
  branch fibre (t = p^2 and t = sqrt(-23) + p^23). Next to sqrt(-23) the two
  candidate Steiner systems have the same invariant J5 modulo p^23, so those
  fibres need 72 p-adic digits.
* The fibres over t = 2 and t = -3703/947 reproduce the Frobenius classes of f1
  and f2 from step 1 at every prime of the table.

Open in step 2:

* Full Euler factors: traces over F_{p^k}. For the character of degree 22 they
  are the known L-polynomials of X; for the others nothing beyond a_p is known.
* Conductors and bad Euler factors of the M_chi, including X.
* More primes. For the seven rational characters only cycle types are needed, so
  the table can be extended cheaply; the point counts that check the character of
  degree 22 stop at 127.
* Whether the M_chi are irreducible. With 28 primes no statistical test of this
  is meaningful: the prime 47, which is 1 mod 23, dominates every second moment.

## 3. The A_8 octic

W = F_2^4 carries a surjection G_Q -> GL_4(F_2) = A_8 that is unramified outside
{2, 3, 23} (Result B). The target is a polynomial of degree 8 (or of degree 15,
for the points of W) with that Galois group whose Frobenius cycle types match
`data/a8_frobenius_predictions.json` at every counted prime.

* Routes: the 2-torsion of Jac(X) through the 120 tritangent planes of the
  canonical model (`scripts/jac2_frobenius_orbits.py`); the fifteen lifts to
  2^11:M23, which are conjugate over Q; a search among octic fields unramified
  outside {2, 3, 23}, filtered by the predictions.
* With a polynomial in hand: discriminant, the Artin L-function of degree 7 as
  the quotient of the Dedekind zeta function by zeta, and a numerical check of
  the functional equation in PARI if the conductor allows it.
* This is the hardest of the three steps and has the highest value: it would be
  the first L-function in the project that can be continued numerically.

Status, 31 December. First stage done: `scripts/tritangent_planes.py` and
`data/tritangent_planes.json`.

* The canonical model (Le Lay's data over Q(sqrt(-23)), as in
  `scripts/achiral/witness.py`) has #X(F_p) points at the primes tested.
* On the quadric, written as P^1 x P^1 where its rulings are rational (4873 a
  square mod p), a tritangent plane is a curve a + b u + c v + u v = 0 for which
  G(u, v)(c + u)^3 is the square of a cubic. msolve finds the 240 solutions
  (120 planes, two signs) in seconds.
* Syzygetic triples (nine contact points on a form of bidegree (2, 2)) give the
  Weil pairing, hence coordinates in F_2^8 for the 120 theta characteristics and
  the matrix of Frobenius. Its characteristic polynomial is the L-polynomial of
  X mod 2 at 47, 59, 71, 73, 101.
* At 59 and 71 the Golay Lagrangian is the only Frobenius-stable Lagrangian, so
  its 15 sets of 8 planes are known there without any further choice.

Second stage done: `scripts/a8_field.py` and `data/a8_field.json`.

1. The planes are lifted p-adically (Newton iteration on the seven equations,
   in the unramified extension of degree 20) for both square roots of -23, at
   p = 59 and again at p = 71. One plane to 384 digits takes a quarter of a
   second.
2. The two conjugate models are projectively equivalent over F_p by a unique
   map that exchanges the marked points; it matches the planes, and the sets of
   planes of the Golay Lagrangian of one model go to those of the other.
3. For each of the 15 sets, the sum of h_1/h_0 over its planes plus the same sum
   in the conjugate model is a trace to K_15. The polynomial of these 15 numbers
   has rational coefficients of at most 283 bits; both primes give the same.
4. The octic comes from a resolvent: the eight letters are eight sets of 630
   four-element subsets of the 15 labels (`scripts/gap/a8_resolvent.g`).

Result: K_W is the splitting field of
x^8 + 8x^6 - 128x^5 + 672x^4 - 1088x^3 + 576x^2 + 256x + 4480, group A_8,
discriminant 2^20 3^4 23^6, totally complex. The field of degree 15 has
discriminant 2^28 3^4 23^14 and 7 real places. All 29 primes of the prediction
table agree for both polynomials. K_W is ramified at 3, so X has bad reduction
at 3.

Open in step 3:

* A proof. The polynomials come from p-adic approximations confirmed at two
  primes. If the true polynomial of the 15 traces differed from the one found,
  one of its coefficients would have more than 4300 bits. Two routes to a
  certificate: a bound for the height of that polynomial (arithmetic Bezout
  for the tritangent equations, with more p-adic digits if the bound asks for
  them), or an exact verification over the field of degree 15 that the sets of
  planes are defined there. A lighter variant of the second: exhibit over the
  field of degree 15 of a nonzero vector of W a curve of bidegree (2, 2) that
  meets X in twice a divisor, which gives a 2-torsion point defined there.
* Done: what can be proved about the polynomials without the p-adic
  computation (`scripts/a8_subfields.py`, `data/a8_subfields.json`): the
  group A_8 by Jordan's theorem, the field of degree 15 inside the splitting
  field of the octic (resolvent of the 30 Steiner systems S(3,4,8)), the
  second field of degree 15 with its polynomial, and the decomposition groups
  at 3 (Z/2 x Z/4, inertia of order 2) and at 23 (order 60, inertia of
  order 15).
* Done: the manuscript states the result (`paper/golay_m23.tex`, Section 4.3):
  Proposition 4.11 (proved), Computation 4.12 (identification with K_W, not
  proved), Corollary 4.13 (bad reduction at 3 and the other consequences,
  conditional), and Question 10.1 asks for the proof.
* Done: a numerical check of the L-function of degree 7 (the quotient of the
  Dedekind zeta function of the octic field by zeta), conductor
  2^20 3^4 23^6. PARI's lfuncheckfeq exceeds 13 GB at this conductor, so
  `scripts/a8_functional_equation.py` sums the theta series itself, with
  2.6 * 10^8 coefficients. Theta(1/t) = t Theta(t) holds to 2 * 10^-11 at
  t = 1.1 and to 10^-10 at t = 1.25; two controls with one wrong ingredient
  fail at the level 5 * 10^-3. Correction of an earlier statement: the
  functional equation of zeta_K / zeta is a theorem (Hecke), so this checks
  the coefficients, the bad Euler factors and the conductor. It is no evidence
  for the Artin conjecture (holomorphy): a pole at a zero of zeta would change
  the identity by roughly 10^-31 of its size.
* Not attempted: the L-functions of the other irreducible representations of
  A_8 (the one of degree 14 belongs to the field of degree 15, conductor
  2^28 3^4 23^14, beyond this method), zeros and special values.
* The two fields of degree 15 (points and hyperplanes of W) are different; the
  p-adic computation gives the action on the 15 sets of planes (hyperplanes),
  and `scripts/a8_subfields.py` gives the other one.

## Order of work

1 first, because its inputs are complete. 2 next, because the chi_22 test gives
an independent check of the class data of step 1 in families. 3 last.
