# Auxiliary covers and the two pairs of Mathieu tails

[__Tail.two_tails__](../lean/M23/Wewers/TwoTails.lean) is the joint existence
theorem. It constructs one mixed-characteristic choice of constants for
all five positions. At each position it gives a finite free central
model, both Kummer transforms, the two residual auxiliary covers, the
two tame quotient charts and their generic splitting fields after a
specified change of base. The two pairs of jumps are $(7,15)$ and
$(8,14)$. The first pair occurs at three positions and the second at two.
[__Tail.two_tail_actions__](../lean/M23/Monodromy/Result.lean) supplies
the labelled $M_{23}$ actions over this model's geometric residue field.

The coefficients and equations below belong to
`Mathieu.LocalTails`. The distinction between a quotient and a marked
$G$-cover matters in [Wewers, proof of Theorem 4.5, pp. 35–36](https://arxiv.org/pdf/math/0205026#page=35).
The formal disk needs a tame lift with its $G$-action and an equivariant
identification with the induced auxiliary cover on the boundary.
Those identifications remain open.

## One integral central model

Let $h$ be the primitive jump, $d=11-h$, $b=\zeta^{e_j}$ for
$e=(6,3,9,4,8)$ and $\zeta$ primitive of order 12. Write $r=b^{-1}$,
so $r^{11}=b$ and $r^d=1$. Use the primitive eleventh root $\eta$
congruent to 2 modulo 23. For each nonzero square $z$ modulo 23,
let $\eta_z=\eta^i$ where $2^i=z$ and $0\leq i<11$. Write $n_z$ for
the least positive representative of $z^h$. With $v=a^{11}$, put

$$
 A=\prod_z(a-\eta_z)^{n_z},\qquad B=\prod_z(a-r\eta_z)^{n_z}.
$$

[CentralAffine](../lean/M23/Wewers/CentralAffine.lean) constructs the
algebra obtained by adjoining $a$ and $Z$ with $a^{11}=v$ and
$Z^{23}=A B^{22}$. Its rank over the affine $v$-line is $11\cdot23$.
Where $v-b$ is a unit, $B$ is a unit and $Y=Z/B$ satisfies the original
equation $B Y^{23}=A$. The map is étale when $11,23,v,v-1,v-b$ are
units. The monic equation makes no normality assertion at $B=0$.

[CentralWitness](../lean/M23/Wewers/CentralWitness.lean) chooses a
localization of the ring of algebraic integers at a prime above 23.
It supplies the three primitive roots of orders 11, 12 and 23 and all
required scales. It proves $\eta-2\in23R$ in this ring. At the generic
point, [CentralGalois](../lean/M23/Wewers/CentralGalois.lean) proves
irreducibility and a nonabelian Galois extension of degree 253 over
$K(a^{11})$. Its two automorphisms satisfy
$\tau\sigma=\sigma\tau^m$ with $m=2^h\bmod 23$. In the residue field,
[CentralCover](../lean/M23/Wewers/CentralCover.lean) recovers the
[central Kummer function](../lean/M23/CentralDatum.lean) and proves
pure inseparability of degree 23 over $k(a)$.

## From the two marks to Artin–Schreier equations

Use $P_\alpha(x)=\prod_z(1-\alpha^i x)^{n_z}$ with the same indices as
above. The sum of the $n_z$ is 92. [CentralLocal](../lean/M23/Wewers/CentralLocal.lean)
and `Tail.marked_charts` give the following formulas for $A/B$ on its
domain of definition.

| Attachment | Local parameter | Ratio | Jump $s$ |
|---|---|---|---|
| Primitive | $x=a$ | $(b^4)^{23}P_{\eta^{10}}(x)/P_{\eta^{10}}(bx)$ | $h$ |
| New | $x=a^{-1}$ | $P_\eta(x)/P_\eta(rx)$ | $22-h$ |

Absorb $b^4$ into the primitive Kummer coordinate. Write $P=P_\alpha$,
$Q(x)=P(cx)$ with $c=b$ or $r$ as in the table. The [verified
coefficient recurrence](../lean/M23/Wewers/LocalJets.lean) gives
$[x^s]P=5,13,14,10$ modulo 23 for $s=7,8,14,15$, respectively.
All lower coefficients of $P-Q$ are in $23R$. For the new tail the
coefficient of $x^d$ vanishes in the residue field **if and only if**
$\bar c^d=1$. Under $c^d=1$, the coefficient at $s$ survives exactly
when $\bar c\ne1$. See `fresh_obstruction` and `at_jump_iff` in
[KummerTails](../lean/M23/Wewers/KummerTails.lean).

Choose $\pi^{22s}=-23$ and set $x=\pi^{23}X$, $Y=1+\pi^s U$ in the
normalized coordinates. The proof constructs two integral polynomials
$F,D$ by coefficient identities, with

$$
 (1+\pi^s U)^{23}Q(\pi^{23}X)-P(\pi^{23}X)
 =\pi^{23s}\big(F(U)Q(\pi^{23}X)-D(X)\big).
$$

The reductions of $F,Q(\pi^{23}X),D$ are $U^{23}-U,1,LX^s$ with
$L\ne0$. Rescaling $X$ by an $s$th root of $L^{-1}$ rescales the
base by its eleventh power. `Transform.normalize` checks the resulting
equation on the auxiliary algebra. This is the coordinate calculation
in [Wewers, equations (18)–(19)](https://arxiv.org/pdf/math/0205026#page=28).

[Auxiliary](../lean/M23/Wewers/Auxiliary.lean) constructs
$X^{11}=V$, $U^{23}-U=X^s$ and also allows $wX^{s-11}$ on the new
tail. The transforms above give **$w=0$**. Over $V\ne0$ the 253
explicit rotations and translations act simply transitively on the
geometric fibers. Over zero there are 23 points with the parameter
$V=X^{11}$. [AuxiliaryGeneric](../lean/M23/Wewers/AuxiliaryGeneric.lean)
proves integrality, degree 253 and that this deck group accounts for
the entire Galois group of the function field, including for arbitrary
$w$ on the new tail.

## Tame quotient charts and the branch test

[The integral equations](../lean/M23/Wewers/TailEquations.lean) are
$y^n=Q(x)$ and $T=yH(x)$, with $Q$ now denoting the source polynomial.

| Jump | $n$ | $Q(x)$ | $H(x)$ |
|---|---|---|---|
| 7 | 1 | $(x^8+17x)^2(x^7+12)$ | $1$ |
| 8 | 2 | $x^3+x$ | $(x^4+6x^2+4)^2(x^2-1)$ |
| 14 | 2 | $x^7+1$ | $x^8+11x$ |
| 15 | 3 | $x^5+17$ | $x^6+2x$ |

[TailBasis](../lean/M23/Wewers/TailBasis.lean) gives rank 23 over
$R[T]$. [TameLevels](../lean/M23/Wewers/TameLevels.lean) applies over
every nontrivial ring with 23 nilpotent. The determinant
$Q'H+nQH'$ controls lifting even at $y=0$. Both new charts are formally
étale everywhere. The primitive ones are formally étale for $T$ invertible.
Along the critical divisor, $T=D^2$ times a unit and [the parameter
test](../lean/M23/Wewers/TameParameter.lean) proves unique infinitesimal
lifting for prescribed $D$. [TailPoints](../lean/M23/Wewers/TailPoints.lean)
counts eight critical points and seven unramified points above zero
on each primitive geometric fiber. [TailCompletion](../lean/M23/Wewers/TailCompletion.lean)
gives a free rank-23 map of 23-adic completions preserving $T$ and
compatible with reduction at every finite level.

**Negative control.** At jump 7 the expanded polynomial
$x^{23}+7x^9+18x^2$ defines the same map in characteristic 23.
For every $x=18+23t$ modulo $23^2$, `expanded_fails` proves that
the expanded polynomial gives $23\ne0$ while the factored equation
gives zero. The marked branch cannot be retained in the expanded
model by moving the lift of that point. The chosen integral chart
uses the factorization.

## What the Galois closure proves

[TailClosure](../lean/M23/Wewers/TailClosure.lean) constructs the
splitting field $E/F$ of $Q(X)H(X)^n-T^n$ for $F=k(T)$ in characteristic
23. The eliminant is irreducible and separable. The 23 roots correspond
to embeddings of the quotient function field, since $y=T/H(x)$ can
be recovered. The action is faithful, transitive and primitive. It
contains a 23-cycle, with no inference about inertia at infinity.

For a field $L$ let $W_L=W(L^{\mathrm{perf}})$ be the 23-typical Witt
ring of its perfection. [WittSheets](../lean/M23/Wewers/WittSheets.lean)
lifts each of the 23 roots uniquely at the Teichmüller representative
of $T$. The lifted roots split the polynomial, their $y$ coordinates
are unique and their reductions retain the labels. [WittFixed](../lean/M23/Wewers/WittFixed.lean)
identifies the fixed field with the image of $\operatorname{Frac}(W_F)$.
[WittClosure](../lean/M23/Wewers/WittClosure.lean) proves that
$\operatorname{Frac}(W_E)$ is the splitting field over this base, with
the same Galois group and action on the lifted sheets.

The [four-tail calculation](tail-monodromy.md) supplies the two inputs
to [`recognize_lift`](../lean/M23/Wewers/TailMonodromy.lean). One labelling
preserves the five-set relation for every Galois element, and there is
an element of order 5, so $g^{253}\ne1$. The action on the lifted sheets
is $M_{23}$ with the same labels. This result uses the Lean compiler for
one finite evaluation. The generic lift uses a perfected residue field.

The [pointed closures](inertia-at-infinity.md) now have inertia of order
253 at infinity. The positive lower jumps are 7, 8, 14 and 15, with
upper jumps obtained by dividing by 11. The local calculation uses
only standard axioms. Identifying the normalizer in the global labelling
uses the same finite evaluation as monodromy.

## Remaining geometric work

The [integral model](integral-special-map.md) gives a common complete
DVR, normalizations at the sections and completed nodes and a special map
in affine charts.

1. Compare these rings to one global auxiliary normalization and verify
   the action and marked special fibre. Construct the marked tame
   $G$-covers on the original disks.
2. Identify the two punctured restrictions equivariantly, including the
   induction to $G$, and apply [affine patching](wewers-affine-patching.md).
   Establish global algebraization and the specialization map (23).

The [acceptance checklist](geometric-acceptance.md) separates these
obligations from the checked equations. The hypotheses in
[FramedLifts](../lean/M23/FramedLifts.lean) remain in force.
