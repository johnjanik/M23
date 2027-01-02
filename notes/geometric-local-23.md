# The ordered action and the pointed coordinate at 23

These calculations use the known seven-model presentation. They complement the Lean arguments. They assume the identification of the models with covers, including the marking convention. This route therefore cannot serve as an independent derivation of those models from branch cycles alone.

## 1. The coefficient algebra

Use the sextic recorded in [the M23 data](https://github.com/johnjanik/M23/blob/712d2ca31589b64ac6eae049eb25346c88ec5854/m23golay/data.py#L38-L39),

$$
 f(X)=X^6-X^5-3X^4-3X^3+X^2+5X+4,\qquad
 A=\mathbb Q[X]/(Xf(X)).
$$

The identification of the Hurwitz algebra with the product of ℚ and the sextic field is the model input cited in [the manuscript](https://github.com/johnjanik/M23/blob/712d2ca31589b64ac6eae049eb25346c88ec5854/paper/golay_m23.tex#L77). Since $f(0)=4$, the Chinese remainder map identifies this product with A. The algebraic checks in [Presentation.lean](../lean/M23/Geometric/Presentation.lean) give separability by an explicit Bézout identity and a natural equivalence from algebra maps to the roots. Its naturality means that postcomposition by a field automorphism acts on the corresponding root by that automorphism. There are seven maps over any splitting field.

A check independent of the geometric application is available in `check_local.py`. The squarefree factor degrees of f at 3, 5 and 31 are respectively 6, 1+5 and 1+2+3. These give transitivity, a 5-cycle and a transposition (by cubing the last Frobenius). The stabilizer of the fixed letter of the 5-cycle is transitive on the remaining letters. Thus the group is doubly transitive, and conjugating the transposition gives every transposition. This proves the global group is the full symmetric group on the six roots. The Lean algebra-map equivalence itself needs no such classification.

## 2. Local splitting and automorphisms

Write $\pi^4=-23$, $s=\pi^2$, $i^2=-1$. Work over the ordered base $K=\mathbb Q_{23}(s)$ and set $E=\mathbb Q_{23}(i,\pi)$. The polynomial of i is irreducible and separable modulo 23, so the extension by i is unramified quadratic. The polynomial of π is Eisenstein over that extension. Thus E has ramification index four and residue degree two over $\mathbb Q_{23}$, and both are two over K. Over K choose the following commuting automorphisms.

| Generator | π | i | Residue action |
|---|---|---|---|
| I | −π | i | Identity |
| F | π | −i | Arithmetic Frobenius |

Modulo 23, $f=(X-5)^2(X+8)^4$. The exact shifted polynomials, in ascending coefficient order, are

```
f(5+X)   [10304, 13915, 7631, 2187, 347, 29, 1]
f(-8+X)  [284188, -211531, 65481, -10787, 997, -49, 1]
```

Divide $f(5+\pi^2 T)$ and $f(-8+\pi T)$ by $\pi^4$. Both quotients are integral, with reductions $18(T^2-7)$ and $8(T^4-15)$. The first residual roots are ±4i. The others are ±8(1−i), ±8(1+i). They are simple and distinct within each polynomial. Hensel uniqueness produces the six roots in E, and determines the entire action by residues. Specifically I negates T in the quartic cluster and fixes T in the quadratic cluster. F sends T to its 23rd power in both. With the additional root 0, the following labels are convenient.

| Local label | Residue of x | Residue of T | Ordered u |
|---|---|---|---|
| 0 | 0 | — | −1 |
| 1 | 5 | 4i | i |
| 2 | 5 | −4i | −i |
| 3 | −8 | 8(1−i) | 11+8i |
| 4 | −8 | −8(1−i) | 11+8i |
| 5 | −8 | 8(1+i) | 11−8i |
| 6 | −8 | −8(1+i) | 11−8i |

Thus $I=(3\ 4)(5\ 6)$ and $F=(1\ 2)(3\ 5)(4\ 6)$ on these **local labels**. The numbers in this table are not the row numbers of the paper's Nielsen table. The other Frobenius lift FI exchanges the two pairs as well. Restrict the two automorphisms to the subfield generated over ℚ by the roots, π and i. They preserve that field by the displayed formulas. For a larger algebraically closed coefficient field one can extend the restrictions. The resulting compatibility is for the chosen place above 23. Over the unordered rational base, inertia can interchange the two marks and the ordered generators should not be confused with generators of the entire rational decomposition group.

## 3. Derivation from pointed equations

The model inputs are pinned to [Le Lay's revision 3f6ab4b](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/tree/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75). See also [the local calculation](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/HURWITZ_LOCAL_23.md), [the branch scaling](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/verification/verify_hurwitz_degree_one_branch_normalization.py) and [the branch-cycle matching](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/HURWITZ_BRANCH_CYCLES.md).

For a sextic root x, put $m=(x-5)(x+8)^2$ and let Y denote the residue of $m/s$. In the two clusters it is respectively $13^2\bar T$ and $-13\bar T^2$, with squares 11 and 5. The displayed roots and the check in §2 show that Y separates the two residual positions in each cluster. The point of the following calculation is to get the actual normalized coordinate from the curve equations, including its sign.

The trace generator of the alternate model is $b=-x^2+x+2$. In the sextic algebra extended by s use

$$
 a=\frac12\left(b-\frac{s}{23}(4-9x-x^2+2x^3)\right).
$$

The program checks the exact degree-12 polynomial of a and both signs of the expression. Only the minus sign makes the coefficient of the 1,3 monomial of the canonical quadric satisfy the specified relative sextic equation for J. This fixes the convention for s without a numerical embedding. The program converts the supplied integral basis and the two quintic map sections to elements $r(x)+s q(x)$ with polynomials of degree below six. For every such coefficient it verifies that r and 23q are 23-integral and that $23q\equiv mB\pmod{23}$ as polynomials. Therefore

$$
 \overline{r+s q}=\bar r(\bar x)-\bar B(\bar x)Y.
$$

This uses $s^2=-23$. All the resulting forms are compared against the constants in [Pointed.lean](../lean/M23/Geometric/Pointed.lean). In each chart form the homogeneous ideal of the quadric, cubic and their six Jacobian minors. The degree-four part of this ideal plus the first coordinate contains all degree-four monomials. Hence there is no point at infinity, and dehomogenization at that coordinate generates the quotient in degrees at most three. The homogeneous degree-four quotient has dimension eight and surjects onto this affine quotient, giving an upper bound of eight. At the displayed singular points, translation and reduction modulo the eighth power of the local maximal ideal give lower bounds 8, 8, and 6+2 in the three charts. The different points in the last chart give comaximal ideals. Equality shows these are all singular points, with these exact lengths, also over the algebraic closure. In particular the point of maximum length is unique in each chart. Its selection is functorial under residue-field automorphisms. The singular lengths and conversion of the source arrays are finite external computations.

The Lean check verifies the points, gradient proportionality, nonzero denominators and the equation $u^{23}D_{\mathrm{norm}}=N$. In the degree-one chart the stored ratio has to be divided by 7, the residue of the third branch value checked independently in §4 below. The two other charts have normalized denominators already.

| Chart | Singular length | N / normalized denominator | u |
|---|---:|---|---|
| Rational | 8 | −1 | −1 |
| Residue 5 | 8 | 5Y | 18Y |
| Residue −8 | 6 | 11−Y | 11+Y |
| Residue −8, secondary | 2 | 1 | 1 |

### Normalization by explicit sextic morphisms

The independent script `normalize.py` provides four binary sextics in each chart. These forms were found by interpolation. Their verification uses only exact polynomial coefficient identities. Their dehomogenizations have greatest common divisor one, and the fourth coordinate has leading coefficient one, so they have no common point even at infinity. They define a morphism from the projective line to projective three-space. Substitution makes both Q and C vanish. Substitution into the two map sections gives the exact rational-function identity $N/D_{\mathrm{norm}}=t^{23}$ with nonzero denominator. The images of 0 and infinity coincide with the reductions of the two original marked points. Evaluation at the displayed u values recovers the singular points in the table.

Here is why these morphisms give the normalization. The two equations have no common surface component, since any such component would have proportional gradients on that component and the singular scheme would have positive dimension. Thus the complete intersection is a pure curve of degree six. The rational function field of the image lies between $k(t^{23})$ and $k(t)$, so the degree of the map to its image divides 23. The pullback of a hyperplane has degree six, so the map degree also divides six. Hence the morphism is birational onto an integral image of degree six. That image fills the entire complete intersection with generic multiplicity one. Complete intersections of the expected codimension have no embedded components, so the curve is reduced. The finite birational map from a smooth projective line is the normalization. The same proof holds after extension to an algebraic closure.

The 23rd root is unique over a perfect field. The ordered convention places the zero mark at zero, the pole mark at infinity and the third branch value at one. Exchanging the marks inverts u. This computes the coordinate on the direct pointed reductions, without claiming a proof of the stable-map contraction for an arbitrary Wewers lift.

## 4. Independent check of the degree-one scaling

The following short local argument uses ordinary Python for the exact coefficient checks. It does not require the upstream Sage ideal saturation. It uses the fact that the given characteristic-zero map has a unique finite nonzero branch value λ. Take the stored ratio $\beta=N/D$ on the degree-one chart before normalizing its third branch value.

At the affine special point $[1,9,18,17]$, the stored sections N and D both vanish. Let Q and C denote the quadric and cubic. The Jacobian of $(Q,C,D)$ in the last three coordinates reduces to

$$
\begin{pmatrix}14&15&22\\8&4&7\\10&1&7\end{pmatrix}
$$

and is invertible modulo 23. Thus the completed curve over $\mathcal O_K$ admits the smooth parameter $T=D$. More precisely the formal implicit function theorem lifts the residue point uniquely with Q=C=0 and D=T. On that arc write $N(T)=\sum n_jT^j$ and form the derivative numerator

$$
 H(T)=T N'(T)-N(T)=\sum (j-1)n_jT^j.
$$

The script solves this three-variable system by Hensel correction at T=0, followed by coefficient recursion, and substitutes back into all three equations. The check runs in $(\mathcal O_K/(s^8))[T]/(T^{14})$, with $s^2=-23$. The resulting $n_1$ is 7 modulo s, and the s-adic orders of the coefficients of H from degree zero through degree ten are

$$
 (\geq 8,\infty,4,3,3,3,3,3,3,3,2).
$$

In particular H is nonzero and the **first** coefficient of minimum valuation among the full series has index at least ten, regardless of the higher coefficients. Divide out the common power of s. Weierstrass preparation gives a distinguished polynomial of degree at least ten times a unit. Its roots in an algebraic closure all have positive valuation. If one root $t$ is nonzero, the parametrization has unit Jacobian there and $\beta'(t)=0$, with $\beta(t)=N'(t)\equiv 7\pmod{\mathfrak m}$. If they are all zero, H vanishes to order at least ten at 0. Then $n_0=n_2=0$, and after cancelling the common factor T the ratio is regular and critical at 0 with value $n_1$. In either case we have a finite nonzero critical value of residue 7. This proves $\bar\lambda=7$. The degree-one singular ratio 16 therefore becomes $16/7=-1$ in the residue field.

## 5. Reproduction

Use the checked-out M23 source at the audited revision and an independent checkout of Le Lay's repository at the pinned revision. Run from the M23 repository root with Python 3.10 or later and assertions enabled. Only the standard library is required. The four input JSON files remain in the original repository. The scripts check their SHA-256 values. The data files are `hurwitz_algebra_candidate.json`, `hurwitz_canonical_models_candidate.json`, `hurwitz_degree23_maps_candidate.json` and `hurwitz_marked_points_candidate.json`.

```sh
python3 scripts/geometric/check_local.py /path/to/M23
python3 scripts/geometric/check_models.py /path/to/frontier-math-m23-cover-investigation/data
python3 scripts/geometric/scale_branch.py /path/to/frontier-math-m23-cover-investigation/data
python3 scripts/geometric/normalize.py /path/to/frontier-math-m23-cover-investigation/data
```

The second check uses [Pointed.lean](../lean/M23/Geometric/Pointed.lean) from this repository by default. Supply its path as a second argument if it lives elsewhere. The finite checks can be reproduced without Sage or Magma. To verify the geometric branch scaling independently, also run the upstream Sage command in the pinned checkout.

```sh
sage -python verification/verify_hurwitz_degree_one_branch_normalization.py
```

The finite calculations do not replace an identification of the generic curves with the seven marked covers, nor a proof that a particular abstract `PatchData` is their geometric reduction. In particular, using the known product algebra already incorporates the existence of a distinguished rational component.
