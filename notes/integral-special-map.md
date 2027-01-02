# One integral base and the special map at 23

[The main theorem](../lean/M23/Monodromy/IntegralResult.lean) is
`Mathieu.LocalTails.Tail.special_models`. Given an algebraically closed
field $k$ of characteristic 23 it constructs one complete DVR with residue
field identified with $k$. For **every** marked position $j$ the result
contains both an [integral model in charts](../lean/M23/Wewers/IntegralResult.lean)
and a [special map in affine charts](../lean/M23/Wewers/IntegralSpecial.lean)
over that DVR's residue field. The two pairs are $(7,15)$ and $(8,14)$.
The theorem has no hypothesis supplying a lift, a special map, compatible
patches or a marked inertia group.

The distinction in [Wewers §2.2](https://arxiv.org/pdf/math/0205026#page=17)
matters. Definition 2.13 specifies a pointed deformation datum. The
construction following it induces components and identifies points to
make a special map. Here the special map is given by algebras, actions
and transition isomorphisms. The last section lists what still needs a
geometric comparison.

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
applied to the intermediate ring proves field generation. This checks
normalization in the selected completed branch. It does not assert a
comparison with the normalization of an entire proper integral source.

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

## Scope and trust

[`integral_models`](../lean/M23/Wewers/IntegralResult.lean) and the
construction from pointed data use only standard Lean axioms.
`special_models` uses [the existing finite evaluation](tail-monodromy.md)
through `labelled_inertia`. The [guards](../lean/M23/Monodromy/IntegralAudit.lean)
and [acceptance checklist](geometric-acceptance.md) record the distinction.

The affine presentation does not yet yield a bundled theorem on stable
pointed curves. Compare the stalks of the glued source with the specified
pullbacks, verify the complete finite branch locus and inertia in the
**closures** and identify the marked quotient. For the auxiliary model
one still needs restriction isomorphisms from a common integral
normalization to the local models, including the action and its reduction.
In particular the purely inseparable central map requires its own quotient
comparison. The mixed-characteristic disk lifts, boundary comparisons
and framed specialization remain separate steps in the [plan](../THINGSTODO.md).
