# From real Nielsen classes to the rational Mathieu cover

## Question and evidence

Why does the passport (2A, 23A, 23B) have a distinguished geometric point?
Use Janik's zero-based numbering throughout. The mirror permutation (2 6)(3 5)
leaves rows 0, 1 and 4. Huang, Jackson, Lee, Poonen, Pries and Zhang
[§3.7](https://arxiv.org/abs/2608.08538v2) determine the orbit sizes 1 and 6.
That decomposition is a check on the argument. Using it to single out the
rational row would make a proposed explanation circular.

The finite calculations in `lean/M23/Achiral.lean`, `Ovals.lean` and
`ConjCohomology.lean` give the following starting data. The identification
with the Hurwitz scheme uses `Nielsen.HurwitzData` in `RealPoints.lean`.

| Row | Ovals | dim V^c | dim W^c | rank N on V | rank N on W |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 4 | 2 | 4 | 2 |
| 1 | 2 | 5 | 3 | 3 | 1 |
| 4 | 1 | 4 | 2 | 4 | 2 |

## 1. Real Tate cohomology — codex/achiral-tate

Take V = H¹par(P₀), W the Golay Lagrangian and N = c − 1 = c + 1 over F₂.
Since N² = 0, the image of W^c in ker N / im N is W^c / (W ∩ im N).
Distinguish this image from the intrinsic Tate group W^c / NW.

* Prove the intrinsic and ambient Tate dimensions from the certified ranks.
* Compute the image dimension. Rank-nullity on im N → V/W gives
  dim(W ∩ im N) = rank N − rank N on V/W. Justify the quotient rank by
  equivariant duality V/W ≃ W* or a direct certificate. Stability alone
  does not imply that rank equality.
* Target image dimensions 0, 1, 0 in row order 0, 1, 4. Audit the actual
  theorem dependencies. Keep any unproved comparison explicit.
* Build from `lean/` with the pinned toolchain using `lake build M23.AchiralTate`
  and `lake build M23`. Require a kernel audit with only propext,
  Classical.choice and Quot.sound for the new results.

The real invariant singles out a candidate. A global descent argument must
also show invariance under every Galois conjugation.

## 2. Canonical degeneration — codex/canonical-degeneration

Start from Le Lay's [pointed reductions](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/main/HURWITZ_LOCAL_23.md)
and [harmonic construction](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/main/HARMONIC_RECONSTRUCTION.md).
Normalize the third branch value to 1 before comparing singular positions.
With z = u(t−1)/(t−u), the marks are 1 and b = u. Let P be the quotient of
z⁸ by (z−1)(z−b). Test these candidate spaces of canonical sections in
characteristic 23.

| Singularity | Candidate basis |
|---|---|
| E₈ | 1, z, z³ + (1+b)z²/2, P |
| A₂ + A₆ | 1, z², z⁴ + (1+b)z³/2, P |

Derive the spaces from the dualizing sheaf, the integral logarithmic
differential and the specialized ramification divisor. Check the coordinate
and differential trivializations at every cusp. The gap sequences alone
do not determine these coefficients. Record a counterexample if either
candidate fails.

## 3. Osculating incidence — codex/osculating-incidence

Form the determinant with basis rows evaluated at a, their first and second
derivatives at a, and the variable basis row. Compare a = 1 and a = b.
Reproduce the preliminary gcd 3z²−2 at b = −1 and resultants −9 and −6
modulo 23 at b²+1 = 0 and b²+b+1 = 0 respectively. Check jet ranks,
homogenization, singular points and relative base change of jet kernels.

Empty special incidence excludes generic incidence by properness if the
relative construction extends. Nonempty special incidence requires a separate
lifting argument. Use Le Lay's constructed harmonic lift for existence.
Account for the local degrees 1, 2 and 4 independently of the desired
global partition and identify all uses of explicit models.

## 4. Torsion differences — codex/torsion-spectrum

For the two totally ramified points A, B set ξ = [A−B] of order 23.
Test kξ ∈ X−X for k = 1,…,11 on each marked curve. Certify membership
by divisors and exclusion by exact algebra. Check k = 1 universally and
k = 3 against [Le Lay's incidence criterion](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/main/HURWITZ_OSCULATING.md).
Changing the order of the marks preserves the test.

## 5. Synthesis — codex/conceptual-fixed-point

Separate existence, uniqueness and descent. A singleton geometric incidence
locus defined over Q is Galois fixed. Seek an intrinsic comparison with the
real Tate image and oval counts. Matching labels is evidence only.
Publish a dependency table distinguishing Lean proofs, external theorems,
reproducible computations, conditional statements and open questions.

## Results and verification

The [fixed-point synthesis](conceptual-fixed-point.md) links the four
investigations, records the remaining hypotheses and gives the commands
to rerun the checks. In particular the full torsion test uses special
base loci for the exclusions and one generic marked model for existence.
