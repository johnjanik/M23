# Inertia at infinity on the four Mathieu tails

Let $k$ be algebraically closed of characteristic 23. For each of the
[four equations](../lean/M23/Wewers/TailEquations.lean), take the splitting
field of $Q(x)H(x)^n-T^n$ over $k(T)$. At the place constructed above
$T=\infty$, the decomposition group is the full inertia group

$$
D=I_0=N_{M_{23}}(P)=P\rtimes H_0,
\qquad |P|=23,\quad |H_0|=11.
$$

In lower numbering $I_r=P$ for $1\le r\le s$ and $I_r=1$ for $r>s$.
The positive upper break is $s/11$. The two different exponents below
are local at infinity. The finite column is the sum on the quotient.

| Tail | Quotient parameter | Finite | Quotient at infinity | Closure at infinity | Lower $s$ | Upper |
|---|---|---:|---:|---:|---:|---:|
| `prim7` | $1/x$ | 8 | 36 | 406 | 7 | $7/11$ |
| `prim8` | $x/y$ | 8 | 38 | 428 | 8 | $8/11$ |
| `new14` | $x^3/y$ | 0 | 50 | 560 | 14 | $14/11$ |
| `new15` | $y/x^2$ | 0 | 52 | 582 | 15 | $15/11$ |

## Lean entry points

- [`Tail.inertia_at_infinity`](../lean/M23/Wewers/InfinityResult.lean)
  constructs a place, wild subgroup and complement for any tail. Its
  only field assumptions are the ones above. `Ramification.lower_iff`
  compares the groups with congruences in the discrete valuation ring.
  `Ramification.exact_jump` gives a witness at the last nontrivial step.
- [`Tail.labelled_inertia`](../lean/M23/Monodromy/Infinity.lean) identifies
  the image of $D$ as the normalizer of the image of $P$ in the same
  $M_{23}$ labelling used by the equivariant Witt lift. The numbering of
  the local series roots is an auxiliary choice. No compatibility with
  the Golay code is assumed for that numbering.
- [`Ramification.differents`](../lean/M23/Wewers/InfinityResult.lean)
  proves the two ideal equalities, degrees 23 and 253, and equality of
  the quotient exponent with the permutation conductor in this chart.
  [`Tail.jumps`](../lean/M23/Wewers/TailEquations.lean) selects the pairs
  $(7,15)$ and $(8,14)$ at the five marked positions.

## The quotient place

Write $w=1/x$ and $F(w)=w^{23}Q(1/w)H(1/w)^n$.
[Reversing the four polynomials](../lean/M23/Wewers/InfinityRecip.lean)
gives $F=1+w^b B(w)$ with $B(0)\ne0$ and $b=14,8,14,10$ respectively.
The identity $nb=2s$ follows by evaluation. In a series coordinate $u$,
put $w=u^n$, take the unique $U$ with $U(0)=1$ and $U^n=F(u^n)$, and put
$q=1/T=u^{23}/U$. Then

$$
q'=-u^{23}U'/U^2,\qquad
\operatorname{ord}_u(q')=23+nb-1=22+2s.
$$

For `prim7`, $q=u^{23}/(1+7u^{14}+18u^{21})$. The derivative starts
with $-98u^{36}$, whose coefficient is nonzero in characteristic 23.

[`quotient_place`](../lean/M23/Wewers/InfinityResult.lean) supplies the
fraction field. At any pole of $T$, the weights of nonzero terms
$A_j(x)y^j$ for $0\le j<n$ are distinct modulo $n$, since $n$ and
$\deg Q$ are coprime. The largest weight determines the valuation.
[`pole_unique`](../lean/M23/Wewers/InfinityUnique.lean) allows arbitrary
ordered value groups. [`normalized_pole`](../lean/M23/Wewers/InfinityValuation.lean)
gives pole orders $n,\deg Q,23$ for $x,y,T$. The displayed rational
parameter has order one. [`completed_pole`](../lean/M23/Wewers/InfinityLocalRing.lean)
carries it to the variable of $k[[X]]$, preserving the derivative order.

For the substitution $X\mapsto q$, the [power series expansion](../lean/M23/Wewers/InfinityExpansion.lean)
makes the target ring finite free over the image. The
[differential calculation](../lean/M23/Wewers/InfinityDifferent.lean)
uses Krull intersection to prove the chain rule for the universal
derivation. The annihilator of the relative Kähler differentials is
$(q')$. The [finite critical charts](../lean/M23/Wewers/InfinityFinite.lean)
give eight points on each primitive quotient and none on either new
one. At each critical point the target has order two and the
[different](../lean/M23/Wewers/InfinityDivisor.lean) has exponent one.
The Jacobian is a unit elsewhere. `degree_check` verifies the numerical
Riemann–Hurwitz identity with $g=(n-1)(\deg Q-1)/2$. It does not construct
a projective curve or independently compute its cohomological genus.

## The place in the splitting field

Pass to $u=z^{11}$ and put $d=11n$. Then $db=22s$. Look for the
23 reciprocal roots in the form

$$
w_j=z^d(1+z^s c_j(z)).
$$

The [rescaled equation](../lean/M23/Wewers/InfinityRoots.lean) reduces
to $C^{23}-bB(0)C=0$, with 23 simple roots. Hensel lifting produces
distinct constants $c_j(0)$ and $c_0=0$ with the chosen indexing.
[`infinity_chart`](../lean/M23/Wewers/InfinityEmbed.lean) embeds the
actual splitting field into $k((z))$. The [comparison on the quotient](../lean/M23/Wewers/InfinitySquare.lean)
commutes on every affine function for the sheet indexed by zero.

A [uniformizer](../lean/M23/Wewers/InfinityUniform.lean) in the field
is a product of powers of $w_0$, $w_1/w_0-1$ and $T$, with orders
$d,s,-253$. This certifies the normalization of the valuation. Its
[completed ring](../lean/M23/Wewers/InfinityCompletion.lean) is $k[[z]]$.
The [valuation ring comparison](../lean/M23/Wewers/InfinityDensity.lean)
identifies $D$ with the stabilizer of the ring and proves that all of
$D$ acts trivially on the residue field. The constants already come
from the base field.

## Counting and detecting automorphisms

An element of $D$ acts on the cotangent line by a scalar $a$.
Fixing $1/T$ of order 253 forces $a^{253}=1$, hence $a^{11}=1$.
Leading terms of $w_j-w_l$ show that the differences of the constants
$c_j(0)$ scale by $a^{d+s}=a^s$. Thus the image of sheet zero and $a$
determine the element uniquely.

Conversely, for each pair $(j,a)$ with $a^{11}=1$ the
[substitution](../lean/M23/Wewers/InfinityMoves.lean) $z\mapsto zR$
with $R(0)=a$ and $R^d=1+z^s c_j$ fixes $T$. Its
[restriction](../lean/M23/Wewers/InfinityAction.lean) realizes that pair
on the original field. This gives exactly $23\cdot11$ elements. For
$a=1$ and $j\ne0$, $zR-z$ has order exactly $s+1$. The
[uniformizer test](../lean/M23/Wewers/InfinityDetection.lean) proves
that divisibility by $z^{r+1}$ is equivalent to congruence on **every**
integral element. This proves the [filtration](../lean/M23/Wewers/InfinityFiltration.lean)
without assuming the conductor of the cover.

The [character](../lean/M23/Wewers/InfinityCharacter.lean) has image
$\mu_{11}$ and kernel $P$. It is faithful on the complement. With left
composition on field elements, conjugation by $g$ multiplies the
translation of a wild element by $\chi(g)^s$. The
[normalizer proof](../lean/M23/Wewers/InfinityGroup.lean) conjugates
the order-23 group to the marked subgroup and uses `card_Nrm`.

## Two checks on the jumps

1. The [Herbrand and Artin sums](../lean/M23/Wewers/InfinityConductor.lean)
   give $s/11$ and $22+2s$. Both $D$ and $P$ are transitive on the 23
   sheets. More generally the [index calculation](../lean/M23/Wewers/InfinityIndex.lean)
   gives $22+22s/m$ for order $23m$ with this filtration. Containment
   in the normalizer forces $m\mid11$. Each quotient exponent excludes
   $m=1$, and the remaining possibility recovers the same jump.
2. [Substitution in the different](../lean/M23/Wewers/InfinityWildDifferent.lean)
   gives $10+11(22+2s)=252+22s$ upstairs. This agrees with the sum
   $(253-1)+s(23-1)$ from the lower groups.

Run `cd lean && lake build M23.Monodromy.InfinityAudit` to check the
[guards](../lean/M23/Monodromy/InfinityAudit.lean). Only the labelled
corollary inherits the [compiled moment evaluation](tail-monodromy.md).
The characteristic-23 calculation supplies a pointed closure. The
[remaining work](../THINGSTODO.md) includes a common integral model,
the marked special map, descent to the original disks and identification
of the two boundaries.
