# The canonical series at 23

## Inputs and scope

We work over a mixed-characteristic DVR with algebraically closed residue field
of characteristic 23, extending the base if necessary. Use the flat projective
canonical (2,3) models, integral special fibres, marked sections A and B in
the smooth locus, and normalized pointed reductions of F. Le Lay,
[Arithmetic and geometry of an M23 Hurwitz scheme](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/paper/main.tex)
(look for “Uniform branch normalization and the harmonic point” and the preceding
pointed reduction computation). The argument extends the primitive differential
method of [the harmonic construction](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/paper/harmonic-construction.tex).
These are external inputs. We do not classify stable covers from the passport.

The generic map β has divisor 23A−23B. The eight simple ramification points
over 1 form R. On the normalization of the closed fibre the map is t²³.
Write u for the principal cusp position after scaling the third branch value
to 1 (in particular 16/7 = −1 modulo 23). Set z = u(t−1)/(t−u), b = u.
The points A, B, the third direction and the principal cusp are now 1, b, 0, ∞.
Let D = (z−1)(z−b) and P be the polynomial quotient of z⁸ by D.

## Lemma under these inputs

The pullbacks of the dualizing sections, written as polynomials times the
indicated rational differential, have the following bases.

| Cusps | b | Differential | Polynomial basis |
|---|---|---|---|
| E₈ at ∞ | −1 or b² = −1 | dz | 1, z, z³+(1+b)z²/2, P |
| A₂ at 0 and A₆ at ∞ | b²+b+1 = 0 | dz/z² | 1, z², z⁴+(1+b)z³/2, P |

### Proof

The total space is normal by Serre's criterion. It is a complete intersection
and regular in codimension one by smoothness of the generic fibre and generic
smoothness of the reduced special fibre over the residue field. The vertical
valuation of β is zero by the nonconstant reduction. Its zeros and poles have
disjoint closures, so normality extends β to a map even at apparent common
zeros of a chosen section pair. Thus the finite flat closure of R has length
eight on the closed fibre, supported at z = 0. Indeed the closure is proper
and quasi-finite, and flat by schematic closure over the DVR.

Take a primitive integral multiple of d log β in the relative dualizing
bundle twisted by A+B. It has nonzero reduction by the uniformizer exact
sequence. Its restriction to the closure of R vanishes by flatness. On the
integral closed curve its zero scheme has length eight by degree, hence
equals this closure's special fibre. This argument does not presume that
the boundary point at zero is smooth. Locally the length of the quotient by
a nonzero section in a trivialization equals the sum of the orders upstairs.
Apply multiplication by its local equation to the inclusion in the normalization.
The kernel and cokernel on the finite-length normalization quotient have
equal lengths. All cusps here are unibranch, so the pulled-back section has
order eight at zero.

The conductor exponents are 8 for E₈ and 2,6 for A₂,A₆, from the semigroups
⟨3,5⟩, ⟨2,3⟩ and ⟨2,7⟩. Equivalently by the residue description of dualizing
differentials, the pulled-back dualizing bundle allows these pole orders.
In the displayed frames the untwisted sections have degree at most six.
The twisted section is therefore a nonzero multiple of z⁸/D times the frame.
Subtract a multiple of d log((z−1)/(z−b)), regular on the normalization
away from the marks and thus dualizing at the cusps. For E₈, b⁸ = 1 and
the resulting polynomial is (z⁸−1)/D = P. In the two-cusp case b⁶ = 1,
so it is (z⁸−z²)/D = P−1. Here dz/z² itself is dualizing at zero since
the local ring has no linear term and the residue is zero. Hence P belongs
to the series in either case.

For completeness, a leading pole of order j is impossible when j−1 is
a semigroup value, by pairing against a local function of that valuation
in the residue criterion. At ∞ for E₈ this leaves degrees 0,1,3,6.
For A₆ the frame is regular and nonvanishing at ∞, leaving 0,2,4,6
(the degree-one simple pole is forbidden). At A₂ the coefficient of z
must vanish. The four-dimensional series realizes all four leading degrees
by elimination. Removing lower terms leaves exactly one unknown coefficient
a in z³+a z² or z⁴+a z³.

Write w = 1/z, h = 1+b and F = zᵈ+a zᵈ⁻¹ for d = 3 or 4.
Since P is monic of degree six, its section is nonzero at the principal
cusp. Ratios of canonical sections by P thus lie in the actual cusp ring.
In particular

    (F/P)² − z^(2d−6)/P = (2a−h) w^(13−2d) + higher terms.

Here the second numerator is either 1 or z². The prospective leading order
is 7 for E₈ and 5 for A₆. Both are gaps. Consequently 2a = h.
This uses the local ring directly and avoids any assumption on which
monomials occur in a global quadratic relation. This proves the lemma.

## Reproduction

Run `python3 scripts/achiral/canonical.py` with SymPy 1.14.
It checks the differential identities, leading coefficients and the
rank-nine product space by restriction of scalars. The geometric reasoning
above is a written proof conditional on the listed inputs, outside Lean.
