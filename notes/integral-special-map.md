# One integral base and the special map at 23

[The main theorem](../lean/M23/Monodromy/GlobalResult.lean) is
`Mathieu.LocalTails.Tail.global_models`. Given an algebraically closed
field $k$ of characteristic 23 it constructs one complete DVR with residue
field identified with $k$. For **every** marked position $j$ the result
contains both a [finite auxiliary model](../lean/M23/Wewers/GlobalAuxiliary.lean)
and a [pointed special map](../lean/M23/Wewers/GlobalPointed.lean)
over that DVR's residue field. The two pairs are $(7,15)$ and $(8,14)$.
The theorem has no hypothesis supplying a lift, a special map, compatible
patches or a marked inertia group.

The distinction in [Wewers §2.2](https://arxiv.org/pdf/math/0205026#page=17)
matters. Definition 2.13 specifies a pointed deformation datum. The
construction following it induces components and identifies points to
make a special map. Here the special map is given by algebras, actions
and transition isomorphisms. The same marked subgroup acts in both
constructions. The final section specifies the scope of the verification.

## The coefficient ring and the failed scale test

Take $R=W(k)[\varpi]$ with $\varpi^{18480}=-23$. The
[construction](../lean/M23/Wewers/IntegralDVR.lean) uses the Eisenstein
polynomial $X^{18480}+23$. The [fraction-field degree](../lean/M23/Wewers/IntegralDVRFraction.lean)
is 18,480. Teichmüller lifts give primitive roots $\eta,\zeta$ of
orders 11 and 12, with $23\mid\eta-2$. A
[simple root after rescaling](../lean/M23/Wewers/IntegralWild.lean)
gives a primitive 23rd root in the same ring.

The old `GeometricData.scales` demanded a root of $-23$ of order $22h$
for **every** positive $h$. A DVR cannot satisfy that. If $v(23)=N$,
choose $h=N+1$. Any such root has positive integral valuation, forcing
$N\ge 22(N+1)$. [`no_unbounded_scales`](../lean/M23/Wewers/IntegralScales.lean)
proves the obstruction. The old localization of the algebraic integers
could satisfy the unbounded condition. Promoting that witness to a DVR
would have made the hypotheses inconsistent.

The revised [interface](../lean/M23/Wewers/CentralWitness.lean) asks for
$22h\mid18480$. The four conductors have least common multiple 840.
Use $\lambda_s=\varpi^{840/s}$. All four satisfy
$\lambda_s^s=\varpi^{840}$ and $\lambda_s^{22s}=-23$.

| Tail | Source thickness | Target thickness | Lower jump |
|---|---:|---:|---:|
| Primitive 7 | 120 | 30,360 | 7 |
| Primitive 8 | 105 | 26,565 | 8 |
| New 14 | 60 | 15,180 | 14 |
| New 15 | 56 | 14,168 | 15 |

## Integral charts

Write $c=\lambda_h^{253}$ and $d=\lambda_{22-h}^{253}$. In three
projective lines with coordinates $(L:L'),(M:M'),(N:N')$ use

$$
ML'=cM'L,\qquad M'N'=dMN.
$$

[The atlas](../lean/M23/Wewers/IntegralNodeGlobal.lean) covers local-ring
points by four charts. [Base change](../lean/M23/Wewers/IntegralNodeTarget.lean)
identifies the two special node rings with the crossing while retaining
both axes. The generic graph is a projective line. On the closed fibre
there is one central component and two distinct outer components.
[The three sections](../lean/M23/Wewers/IntegralNodeModel.lean) remain
disjoint and have normalized labels $0,\infty,1$.

The [central equation](wewers-tail-covers.md) is finite free of rank
253 over the affine base. At all 22 marked sections, including $B=0$,
start with $Z^{23}=AB^{22}$. Locally the right side is $t^m U$ with
$U$ a unit and $23\nmid m$. If $ma=1+23b$, use
$q=Z^a/t^b$. Then $q^{23}=tU^a$ and $ZU^b=q^m$.
[The proof](../lean/M23/Wewers/IntegralBranch.lean) checks the fraction
field, finiteness and integral closure without dividing by $B$ at its zeros.

At an attachment put $uv=\lambda_s$. In the normalized Kummer
coordinate, set $Y=1+u^s$ and $x=u^{23}Z$. After division by $u^{23s}$
the equation at the crossing is $1-LZ^s=0$ with $L\ne0$.
[Hensel lifting](../lean/M23/Wewers/IntegralAuxNode.lean) supplies the
unit $Z$ and verifies the original equation with unit denominator.
The two parameters of the completed target pull back to

$$
(u^{23}Z)^{11},\qquad (v^{23}Z^{-1})^{11}.
$$

Their product is $\lambda_s^{253}$. The
[normalization theorem](../lean/M23/Wewers/IntegralNormalization.lean)
proves injectivity, finiteness and integral closure. To identify the
field, choose $sm=1+23n$. The field containing $x,Y$ and the target
contains $(Y-1)^m/x^n=uZ^{-n}$ and hence $vZ^n$. These two functions
give the source parameters up to units. [Nakayama's lemma](../lean/M23/Wewers/IntegralBirational.lean)
applied to the intermediate ring proves field generation.

## From the generic field to the local models

Let $K=\operatorname{Frac}R$, $t=a^{11}$ and let $E$ be the field of
the marked Kummer equation over $K(a)$. Its degree over $K(t)$ is 253.
On each affine chart with ring $A$ take the integral closure $D_A$ in
**this** $E$. [Finiteness](../lean/M23/Wewers/GlobalCompletionFinite.lean)
uses the monic quadratic presentation over a polynomial ring for the
crossings. [Restriction](../lean/M23/Wewers/GlobalOpen.lean) to $D(x)$
means precisely that $x^n z$ lies in $D_A$ for some $n$. The
[atlas](../lean/M23/Wewers/GlobalCompletionAtlas.lean) proves equality
of these sets of rational functions on adjacent charts. The field
action preserves each ring and its principal opens.

For a completed target ring $S$ and proposed normal source $T$, the
[comparison](../lean/M23/Wewers/GlobalCompare.lean) is an isomorphism
$S\otimes_A D_A\simeq T$. Its image in $\operatorname{Frac}T$ on
$s\otimes z$ must equal $g(s)\iota(z)$ for the specified field
embedding $\iota$. Here is why the comparison is an isomorphism.

1. A basis stays independent after extension of scalars. At a node,
   [the degree bound](../lean/M23/Wewers/GlobalCompletionRank.lean)
   uses order 253 on an axis. At a wild section the power basis has
   size 23 over the intermediate line.
2. [Faithfully flat descent](../lean/M23/Wewers/GlobalDescent.lean)
   after localization shows that a generic function integral in the
   completed ring can be represented after clearing a denominator
   invertible there.
3. [Generation at the node](../lean/M23/Wewers/GlobalGeneration.lean)
   uses the two recovered parameters above and Nakayama's lemma.
   [The two field embeddings](../lean/M23/Wewers/GlobalNodeField.lean)
   use reciprocal coordinates and retain the factor on the primitive
   Kummer generator.
4. Over the two wild marks, [the intermediate line](../lean/M23/Wewers/GlobalCompletionBranchQuotient.lean)
   gives the same integral closure as the quotient line. The
   [simultaneous tensor comparison](../lean/M23/Wewers/GlobalCompletionSplit.lean)
   splits each target completion into eleven source disks. It specifies
   the image of every pure tensor in all eleven factors.

### Group transport and reduction

[The generator identification](../lean/M23/Wewers/GlobalLabel.lean)
uses the horizontal and vertical transformations on those same disks.
They satisfy $\tau\sigma=\sigma\tau^m$ for $m=13$ or $3$ and do
not commute. [The group calculation](../lean/M23/Wewers/GlobalGroup.lean)
derives the orders and builds an isomorphism to $N_{M_{23}}(P)$
sending the generators to the marked horizontal permutation and $G_2$.
Keeping a section label fixed during rotation [fails already on the
coordinate](../lean/M23/Wewers/GlobalControl.lean).

At either [completed node](../lean/M23/Wewers/GlobalNode.lean) the
full group acts faithfully. Its fraction-field action commutes with
$\iota$ on every element. [The induced actions](../lean/M23/Wewers/GlobalLevels.lean)
on coefficient quotients include every power of the uniformizer. The
two horizontal weights on the intermediate coordinate are $\eta$
and $\eta^{-1}$.

At the generic point of the central special component, first localize
$R[a]$ at the kernel of coefficient reduction. The
[normalized order](../lean/M23/Wewers/GlobalCentral.lean) is a DVR
with uniformizer $\varpi$ and residue field the reduced Kummer field.
[Its specialization](../lean/M23/Wewers/GlobalResidue.lean) sends
$a$ to $z^{23}$ and $Y$ to the specified rational function. Injectivity
of Frobenius determines the reduction on the whole order. Horizontal
transport acts by $z\mapsto 2z$. The vertical action is trivial on
this component. [On the induced charts](../lean/M23/Wewers/GlobalCharacter.lean)
the reciprocal coordinate has the inverse action and the logarithmic
differential has the conjugation eigencharacter.

## The marked special fibre

* [Central field](../lean/M23/Wewers/IntegralCentralFibre.lean).
  On the normalized centre $a=z^{23}$ and $a^{11}=z^{253}$. Both
  [affine closures](../lean/M23/Wewers/IntegralCentralClosure.lean)
  are free of rank 253. The rational
  [logarithmic derivative](../lean/M23/Wewers/IntegralDifferential.lean)
  has orders $h-1$ and $22-h-1$ at the attachments. The two orbits
  have [opposite residues](../lean/M23/Wewers/IntegralPoles.lean)
  with the ordered classes $23A,23B$.
* [Pointed closures](../lean/M23/Wewers/IntegralMatchPointed.lean).
  Both use $P=\langle G_2\rangle$ and the same complement $H$ in
  $D=N_G(P)$. The pointed stabilizer is $P\rtimes H$ of order 253.
  Its two characters multiply to one on **all** of $D$. The
  [incidence graph](../lean/M23/Wewers/IntegralMatchGraph.lean) has
  40,320 centres and two connected tails. Each centre has two attaching
  nodes and 11 marks of each wild class. The graph is connected and
  every vertex has at least three flags.
* [Finite charts](../lean/M23/Wewers/IntegralSpecialChart.lean).
  Over a crossing use polynomial functions on the induced central
  lines and functions in the normalization over $k[1/T]$ on the tail.
  The ring imposes equality of the two residues on every translate.
  [The local pullback](../lean/M23/Wewers/IntegralMatchLocalMap.lean)
  uses the actual valuation rings. Its completion is the formal node.
* [Gluing](../lean/M23/Wewers/IntegralPaired.lean). On the tail open
  the localized chart agrees with the localization of the normalization
  over $k[T]$. On the central open the ring is a product of Laurent
  rings indexed by $G/D$. The transition inverts the coordinate on each
  factor. It [commutes with the action](../lean/M23/Wewers/IntegralTransition.lean)
  because the two characters are inverse. The target projection
  [agrees on the localizations](../lean/M23/Wewers/IntegralSpecialProjection.lean).
  The [simultaneous ring](../lean/M23/Wewers/IntegralJointMap.lean)
  uses one rational function on each tail and one per translated centre,
  read in reciprocal coordinates. Independent choices of the two
  central germs would lose this condition.

### Stalks, markings and stability

[The source localizations](../lean/M23/Wewers/GlobalStalkResult.lean)
are the prescribed fibre products of valuation rings. The completed
maps agree with [the two substitutions](../lean/M23/Wewers/GlobalRegularMap.lean)
of order 253. [The regularity test](../lean/M23/Wewers/GlobalRegular.lean)
classifies every closed point on the target and source charts. Each
crossing is an ordinary node, and the other local rings are DVRs.

| Component | Number | Nodes per component | Marks per component |
|---|---:|---:|---:|
| Central line | 40,320 | 2 | 22 |
| Primitive tail | 1 | 40,320 | 5,100,480 |
| New tail | 1 | 40,320 | 0 |

[The wild flags](../lean/M23/Wewers/GlobalFlags.lean) give 887,040
distinct maximal ideals. [Contraction](../lean/M23/Wewers/GlobalFiniteContraction.lean)
identifies the target sections and excludes the nodes. On the
[finite normalizations](../lean/M23/Wewers/GlobalFiniteMarks.lean)
only $T=0$ on the primitive tail ramifies. Its single orbit has inertia
of order two in class $2A$. The [pointed presentation](../lean/M23/Wewers/GlobalPointed.lean)
checks connectivity, stability, equivariance and both pointings together.

The [fixed-ring calculation](../lean/M23/Wewers/GlobalQuotient.lean)
is a necessary distinction. On a crossing the invariant pairs belong
to $k[z^{11}]$ and $k[1/T]$ with equal residues. The pullback uses
$k[z^{253}]$ on the first branch. The pair $(z^{11},0)$ is fixed
and is missing from the pullback. Every fixed pair has its 23rd power
in the pullback. Wewers Definition 2.14 asks for an equivariant marked
map with stably marked source. Replacing it by a fixed-ring equality
would reject this example.

## Scope and trust

[Unique valuative extension for the target](../lean/M23/Wewers/GlobalProperTarget.lean)
works even when both smoothing parameters vanish. The
[relative extension proofs](../lean/M23/Wewers/GlobalValuative.lean)
apply to the finite source charts and compare lifts on overlaps.
The formalization uses affine presentations throughout. It does not
package them as Mathlib schemes with a bundled proper morphism.

The Wewers modules use standard Lean axioms. The sole additional
dependency of `global_models` is the existing [finite moment
calculation](tail-monodromy.md) through `labelled_inertia`. See the
[guards](../lean/M23/Monodromy/GlobalAudit.lean) and the
[geometric checklist](geometric-acceptance.md). [Section 3](../THINGSTODO.md)
starts the mixed-characteristic tame disk lifts. Equivariant boundary
matching, patching, algebraization and framed specialization remain open.
