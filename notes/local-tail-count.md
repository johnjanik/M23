# The harmonic position and the local degrees from the branch classes

## Result and proof boundary

Work at 23. Order the two wild classes over $K=\mathbf Q_{23}(\sqrt{-23})$,
the quadratic cyclotomic subfield. Mark the two wild values 0 and infinity
and the tame value 1. The argument below gives the following count, using
the special-map lifting theorem of Wewers and a finite computation for the
geometric groups of four tails. It never reads a characteristic-zero model,
a moduli polynomial, a discriminant or a global orbit partition.

| Primitive and new lower jumps | Principal attachment u on the normalized central source | Ordered lifts per position | (e,f) over K | Local degree |
|---|---|---:|---|---:|
| 7, 15 | −1 | 1 | (1,1) | 1 |
| 7, 15 | two primitive fourth roots | 1 | (1,2) | 2 |
| 8, 14 | two primitive third roots | 2 | (2,2) | 4 |

The proof constructs enough special maps to exhaust the known seven
geometric points. There is no assumption that every degeneration has the
ansatz used below. The count concerns the stable map, before any contraction
to an integral canonical complete intersection. The local singleton by
itself does not imply a global rational point.

This is a written mathematical argument with **partial formalization**.
[LocalTails.lean](../lean/M23/LocalTails.lean) proves the polynomial
identities, the group implication from five-set preservation, the residue
equations, and the exhaustion and orbit theorems under the explicit
structure `PatchData`. The next layer constructs `PatchData` from a family of framed lifts and
a marked reduction map. The [generic monodromy proof](tail-monodromy.md)
checks all four tails in Lean with one compiled finite calculation.
The remaining geometric inputs are detailed in [§8](#8-lean-proof-boundary).

## 1. Choosing signatures

Put $G=M_{23}$, $P=C_{23}$, $D=N_G(P)=P:H$, $H=C_{11}$, and use the
degree-23 point quotient. The tame branch has eight simple ramifications.
Riemann–Hurwitz gives genus four. A two-tail construction with wild
inertia D and quotient genera g and 4−g needs infinity differents
$36+2g$ and $52-2g$. Indeed the primitive tail also has the eight finite
ramifications and the new tail has none. The different at a totally
ramified point of the quotient with inertia $23:m$ and lower jump j is
$22+22j/m$, by the conductor of the permutation representation.
For m = 11 this suggests jumps $7+g$ and $15-g$. Try g = 0 and 1.

The g = 0 pair and its harmonic gluing come from F. Le Lay's
[local construction](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/paper/harmonic-construction.tex).
We use those characteristic-23 equations up to scaling. The extra pair,
the residue enumeration, and the saturation argument are described below.

## 2. Tail equations over the algebraic closure of the residue field

In each case take the smooth completion and point it over infinity.

* **7.** $T=X^{23}+7X^9+18X^2=(X^8+17X)^2(X^7+12)$.
  The derivative is $17(X^8+17X)$.
* **8.** $Y^2=Q=X^3+X$, $T=Y F^2 L$, where
  $F=X^4+6X^2+4$ and $L=X^2-1$.
* **14.** $Y^2=X^7+1$, $T=Y(X^8+11X)$.
* **15.** $Y^3=X^5+17$, $T=Y(X^6+2X)$.

Here is a way to find the second pair. Seek an elliptic primitive tail
with the order-four pointed symmetry $(X,Y)\mapsto(-X,iY)$, $i^2=-1$.
A pole of order 23 and four pairs of double zeros suggest $YF^2L$ with
$F=X^4+aX^2+b$, $L=X^2+c$. In $2Y\,dT/dX$ divide out F. To leave
a nonzero constant, the coefficients in degrees 6,4,2 must vanish:

    15a + 19c + 21 = 0
    11ac + 13a + 7b + 17c = 0
    9ac + 3bc + 5b = 0.

Searching the ground field with bc nonzero gives (6,4,−1).
For a genus-three new tail try $Y^2=X^7+1$, $T=Y(X^8+aX)$.
The residual coefficient is $9a+16$, forcing a = 11.

For $Y^n=Q$, $T=YH$, the differential factor is $nH'Q+HQ'$.
It is $19F$, 22 and 10 respectively for the last three equations.
All required factors are simple and disjoint. At Q = 0 use Y as parameter.
Thus the primitive maps have finite fibre of type $2^8 1^7$ at zero and
the others are étale over the affine line. All have a single pole of order
23. The [exact checks](../scripts/tails/equations.py) include the search.
Section 3 proves the geometric groups. The [local calculation](inertia-at-infinity.md)
constructs the place and computes its inertia directly. The wild subgroup
has order 23. The full inertia group has order $23m$ with $m$ dividing 11.
None of the four quotient differents at infinity is a multiple of 22,
forcing $m=11$ and confirming the jumps.

## 3. A finite certificate for geometric monodromy

For the radical equations first use $t=T^n$ and the polynomial $f=QH^n$.
The jump-14 polynomial is $X^{23}+5X^9+6X^2$. It is the jump-7 polynomial
after substituting $aX$ and dividing by $a^{23}$ with $a^{-7}=2$.
The other two polynomials are those of cases 8 and 15 in
[monodromy.py](../scripts/tails/monodromy.py). A cyclic base change of
degree two or three leaves a simple nonabelian Galois group unchanged
by linear disjointness. The recovered Y is $T/H$.

The following argument explains why the finite computation proves a
generic assertion. Work over $k=\overline{\mathbf F}_{23}$ and at an
ordinary value $t_0$ with $f(X)-t_0$ irreducible over the field of 529
elements. Label its roots by successive 529-powers, allowing reversal.
Hensel lift to formal roots $r_j$ in $s=t-t_0$. Transfer the binary
Golay heptads to these labels via the repository's cycle G2. For
$0\le e_i\le22$ consider the formal moments

$$
M_e=\sum_{B}\prod_{i=1}^5\sum_{j\in B}r_j^{e_i}.
$$

The outer sum is over the 253 heptads. Repeated indices are allowed.
At order zero the script sums eleven representatives, taking traces over
their 23 translates. The trace Gram matrix in the power basis is computed
by summing root powers. A reversed labelling reverses translation and
gives the same trace procedure. There are 80,730 sorted exponent tuples.

In each case $f'$ divides f. Thus $t\,dr_j/dt=(f/f')(r_j)$.
Reduce $eX^{e-1}f/f'$ modulo $f(X)-t$ by a single division by f.
The quotient has degree less than 23. Acting in each of the five slots
gives $tM'=(A+tB)M$, with A,B over the prime field. Consequently

$$
(k+1)t_0 M_{k+1}=(A+t_0 B-kI)M_k+B M_{k-1},\qquad M_{-1}=0.
$$

Here subscripts denote Taylor order. Only orders through ten are needed,
so division is legal. The script verifies that every coefficient of order
$1\le k\le10$ with $23k>\sum e_i$ vanishes. The field basis is
$1,i$ with $i^2=2i-5$. The dense products have inner dimension 23,
the sparse sums at most 115 terms per row and the trace sum eleven terms.
Entries are reduced after each field product modulo 23. Even before
reduction the intermediate integers are below $10^9$, within signed 64 bits.

**Why ten orders suffice.** Put $L(X,r)=(f(X)-f(r))/(X-r)$ and form

$$
B_*(X_1,\ldots,X_5)=\sum_B\prod_i\sum_{j\in B}L(X_i,r_j).
$$

Replace each moment by its Taylor polynomial through order ten to obtain
B. Giving each X weight one and t weight 23, B has weight at most 110:
each divided difference has total degree at most 22 and the moment
test bounds the t-degree. Put $D=\prod_i f'(X_i)$ and let Δ be the
five-variable Vandermonde. On tuples of distinct roots $B_*/D$ equals
the number of heptads containing the five labels, either zero or one by
the Steiner property. On repeats Δ vanishes. Therefore

$$
\Delta B(B-D)=0\pmod{(f(X_i)-t)_{i=1}^5,\ s^{11}}.
$$

Indeed evaluation on the formal roots is an isomorphism of the split
algebra over the truncated power series ring, since differences are units.
Monic reduction in the five variables cannot increase weight. The
remainder has weight at most $10+110+110=230$, so each coefficient
has t-degree at most ten. Divisibility by $s^{11}$ makes it identically
zero. Thus B/D takes only 0 and 1 generically on distinct roots, and
its value on each formal tuple equals its value at the centre. It
follows that geometric monodromy preserves the five-subset relation.

A heptad is recovered by adjoining to any four of its points the three
possible fifth points. The subgroup is transitive because f is a
degree-23 polynomial map. Inertia over zero has order 2, 4 or 3,
respectively for polynomial cases 7, 8 and 15, by the root multiplicities.
None divides 253. The repository's Steiner automorphism and transitive
subgroup theorems give exactly $M_{23}$; see `LocalTails.monodromy`.
This argument needs no specialized characteristic-zero covers.

## 4. Deriving the harmonic position

On the auxiliary central line with coordinate a, write $v=a^{11}$.
Put the primitive and new attachments at 0 and infinity, and the two
ordered wild values at 1 and b, where $b\ne0,1$. For primitive jump
h = 7 or 8 and new jump 22−h take

$$
\omega=11(1-b)\frac{a^{h-1}\,da}{(a^{11}-1)(a^{11}-b)}.
$$

Its orders at the two attaching points are h−1 and 21−h. The action
$a\mapsto\chi^{h^{-1}}a$ of H, using the inverse modulo 11 of h and
the conjugation character χ on P, gives the required eigencharacter.
The residue at a = 1 is 1. For $r^{11}=b$ the residue at r is
$-r^{h-11}$. Within each orbit the residues differ by elements of
$\mu_{11}$, exactly the squares of the prime field. Kummer exponents
at the two wild marks are read from these logarithmic residues: locally
a unit times a parameter to exponent m has logarithmic residue m.
Changing the chosen generator rescales both, and changing a lift in an
H-orbit multiplies by a square. The two order-23 classes correspond to
the square and nonsquare exponents by $N_G(P)=23:11$.

Consequently the second residue must have eleventh power −1, equivalently

$$
b^{11-h}=1.
$$

Conversely this condition makes the second residue a nonsquare in
$\mathbf F_{23}^\times$, since all roots of $Z^{11}+1$ are there.
All residues are then in the prime field. Subtracting the logarithmic
differential of the product of the linear pole factors raised to their
integer representative residues leaves a holomorphic differential on
the line, hence zero. Thus we have an actual multiplicative datum.

For h = 7 the nontrivial fourth roots give −1 and the two roots of
$b^2+1$. For h = 8 we get the two roots of $b^2+b+1$. These five
positions are distinct. To read them on the degree-23 quotient, write
$a=c^{23}$ on the inseparable component and $z=c^{11}$, so $v=z^{23}$.
Indeed the central D-set of sheets is transitive with stabilizer H.
Normalize the target by $\beta=b(v-1)/(v-b)$ and write $b=u^{23}$.
Then

$$
\overline\beta=t^{23},\qquad t=u(z-1)/(z-u).
$$

The primitive attachment has t = 1 and the principal (new) attachment
has t = u. Since $23\equiv-1$ modulo both 3 and 4, u is the inverse
of b. In particular u = −1 is harmonic relative to 0, infinity, 1.
There $t=(1-z)/(1+z)$, and the central datum is precisely the
harmonic datum with $\omega=-a^6\,da/(a^{22}-1)$.
The split into the harmonic position, a fourth-root pair and a third-root
pair is derived before counting lifts.

## 5. Constructing and counting lifts

We use S. Wewers, [Three point covers with bad reduction](https://arxiv.org/abs/math/0205026),
Definitions 2.7 and 2.13, Proposition 3.11, §4.2, Proposition 4.4 and
Theorem 4.5. For the automorphism issue see B. Selander,
[Counting three-point G-covers with a given special G-deformation datum](https://doi.org/10.1007/s00229-010-0411-z).
We avoid using the general unframed automorphism formula of Wewers.

For each position the signature ratios are $h/11,0,0,(22-h)/11$.
Exactly three are below one, none is one, all are below two. The two
attaching points are fixed by H. Choose a point above infinity in each
connected tail closure and identify inertia with D and the complement
with H, possible by Sylow conjugacy and conjugacy of complements.
The full tail groups already generate G. These are the compatibility
conditions of Definition 2.13. Gluing their translates to the induced
central curve gives a special G-map. Its lifts have finite class 2A and
opposite wild classes by §4. Distinct positions cannot give the same
ordered lift: stable reduction recovers the marked central line, with
its tame direction and its new attachment. A marked automorphism fixing
three distinct directions is the identity.

Write $h'=22-h$. Over the maximal unramified base the **framed**
patching choices number $22hh'$. Here and below inertia is unchanged
on passing to the completion of the maximal unramified extension.
For the primitive tail alone the patching choices form a cyclic torsor
of size $22h$ with transitive tame inertia action (§4.2.1–2).
The two choices of wild-class ordering interchange under a nonsquare
cyclotomic unit. The ordering is determined on the primitive patch:
its common identification λ of the auxiliary wild group with P fixes
both residue classes. Inertia over K therefore has a single cycle of
length $11h$ on the chosen primitive patches. Each has $h'$ compatible
new-tail patches by the common-λ description.

### Forgetting the new-tail patch

The new tail has $h'$ pointed symmetries covering distinct target
scalings. For jump 14 act by $(X,Y)\mapsto(aX,cY)$ with $a^7=c^2=1$;
for jump 15 take $a^5=c^3=1$. In each case T scales by ac, of full
possible order. A quotient symmetry lifts to the normal closure,
for example by acting on ordered sheets and identifying the component
by a relabelling. The resulting action on G can be made trivial by
an inner correction: the change of labels normalizes the permutation
group after identifying the chosen component, and $N_{S_{23}}(G)=G$.
Equivalently use trivial Out(G) and self-normalization of the point
stabilizer. The pointed wild place is fixed since $N_G(D)=D$.
The symmetry therefore fixes every attaching point and extends by
identity elsewhere.

In the patching description precomposing at the new tail changes
only its formal isomorphism. Distinct target scalings act freely on
that isomorphism, since even their germs at infinity differ. Thus
these $h'$ choices form one orbit and give the same unframed lift.
Forgetting all frames consequently gives a map from the $11h$
primitive patches to the ordered Nielsen set. Inertia acts transitively
on its image even in the (8,14) case where the two jumps have gcd two.
Transitivity of the full framed patching set is not needed.

### Bounding remaining identifications

An isomorphism after forgetting the frame acts on the special fibre.
On the marked central target it is the identity, and the chosen central
component must map to itself: its stabilizer D is self-normalizing.
There are at most eleven restrictions on that component, since the
separable part has degree eleven and the purely inseparable part has
no deck transformations. On the primitive tail the pointed G-equivariant
symmetries inject into the symmetries of the degree-23 quotient. A
symmetry invisible there is a deck transformation of the full closure
centralizing G and is trivial. The wild point and tame target value
are fixed.

* Jump 7 has at most seven. An affine substitution preserving the
  critical set has no translation since the eight critical points sum
  to zero. Comparison of the three powers gives a seventh root of unity.
* Jump 8 has at most four. The elliptic curve $Y^2=X^3+X$ pointed at
  infinity has four automorphisms in characteristic 23 (or compare
  the pole bases of orders two and three directly).

Restrictions to the central and primitive components determine the
action on the primitive patch. Indeed a special-map automorphism
trivial there changes neither λ nor the primitive formal isomorphism
in Wewers §4.2.2. Thus every unframed lift has at most $11a_h$
primitive representatives, where $a_7=7$ and $a_8=4$. This is an upper
bound; no independence of all possible restrictions is assumed.

### Saturation

Each fourth-root position therefore contributes at least $77/77=1$
ordered lift. Each third-root position contributes at least $88/44=2$.
The repository's kernel-checked `Mathieu.ncard_NiIn` gives seven in all.
The five disjoint lower bounds already sum to seven. Equality holds in
every bound, with no remaining lifts. In particular we did not need to
assume uniqueness of either tail equation in its signature.

## 6. Local decomposition and what it proves

Inertia over K has the five orbits just counted. A residue Frobenius
takes the position to its 23rd power. Even if one worries about choices
of tail identifications under Frobenius, uniqueness of the position
partition and saturation leave no further possibilities for its target
fibre. It fixes −1 and exchanges the two members of each pair. Combining
this with transitive inertia in each fibre proves the table. It also gives
the reduction-position polynomial

$$
(U+1)(U^2+1)(U^2+U+1)
$$

on the five geometric positions. Over the original rational base the
degrees remain 1,2,4. An inertia element outside the ordered subgroup
interchanges the marks and acts on positions by inversion, since the
normalized t-coordinate changes to $1/t$. Thus over the rational
23-adic base both pairs become single inertia orbits, of sizes two and
four respectively, with residue degree one. The two base conventions
must be distinguished.

The harmonic reduction here is a pointed stable-map statement. The
additional canonical contraction for the harmonic case is treated in
Le Lay's local construction. We have not independently proved the
existence of integral canonical contractions of both other types solely
from their tail data. Nor does the local singleton imply a global
singleton without a separate Galois-invariant test.

### Checking the action on individual points

For the explicit ordered algebra at 23, the target fibre alone permits two
additional Frobenius permutations of order four. Both preserve the orbit table
and the unique joint fixed point. With marked agreement at one fixed place,
also require $F^2(x)=x$ on every point of the seven-element set. This distinguishes
the two lifts in the ordered decomposition image. See the
[acceptance checklist](geometric-acceptance.md) and the
[proof and counterexample](../lean/M23/Geometric/Acceptance.lean).
The combinatorial orbit count above uses only transport between fibres.

## 7. Verification and dependencies

From the repository root, with the pinned Lean toolchain and a populated
Mathlib cache, run

```sh
python3 -m pip install -r scripts/tails/requirements.txt
python3 scripts/tails/equations.py
python3 scripts/tails/monodromy.py
(cd lean && lake build)
```

Expected cyclic orientations for polynomial cases 7,8,15 are +1,−1,+1.
They concern the labelling at the finite expansion centres, not a
choice of the ordered generic passport. The only repository data
imported by the tensor calculation are finite permutation and code data
from `lean/gen`.

In Lean the five indices are −1, the fourth-root pair and the third-root
pair in that order. `PatchData.patch` records the primitive representatives,
`tag` bounds equal-image multiplicity by indexing each fibre separately,
`distinct` records uniqueness of stable position, `step` records the
ordered primitive cycle, and `transport` gives the Frobenius permutation
on positions. The structure assumes neither surjectivity onto all seven
points nor the desired fibre sizes. The theorems `exhaust`,
`inertia_fibre`, `local_orbit`, `local_degrees` and `harmonic_unique`
supply the finite argument. Section 8 describes how much of §5 now has a Lean proof.

## 8. Lean proof boundary

All names below lie in `Mathieu.LocalTails` except for the compiled
implementation in `M23.Native.Tail`. From `lean/`, run

```sh
lake build M23.Wewers.Audit M23.Monodromy.InfinityAudit M23.CentralDatum M23.TailCertificate M23.MomentRecurrence
lake build
```

### Pointed tails at infinity

[`Tail.inertia_at_infinity`](../lean/M23/Wewers/InfinityResult.lean) constructs
a place above infinity and computes its ramification groups from the
valuation ring. [`Tail.labelled_inertia`](../lean/M23/Monodromy/Infinity.lean)
identifies its group with the normalizer in the same labelling used for
the Witt lift. [The integral construction](integral-special-map.md)
matches both pointed stabilizers and gives the finite affine charts
and their localized transition isomorphisms. The passage to a global
marked stable cover still needs the comparisons in [§2](../THINGSTODO.md).

### From the closed boundary to the ordered Nielsen set

[BoundaryLifting](../lean/M23/BoundaryLifting.lean) proves the affine
boundary step of Wewers §4.2.3. For formally étale R-algebras A, B
complete for ideals I, J, respectively, an R-algebra isomorphism
$A/I \simeq B/J$ lifts uniquely to an R-algebra isomorphism
$A \simeq B$. Formal smoothness gives maps in both directions.
Formal unramifiedness and separatedness give uniqueness and prove that
the composites are identities. The same uniqueness lifts a commuting
square of automorphisms, so equivariance can be checked on the closed
fibre.

[FramedLifts](../lean/M23/FramedLifts.lean) applies this to an indexed
family of boundary problems. For each patch, `Descent.etale` proves that
there is exactly one family of lifted boundary identifications.
`Descent.lifting` composes this with effective patching and algebraization
on isomorphism classes. `Descent.equivariant` proves that this equivalence
and its inverse commute with a group action when the restriction maps do.

**Geometric inputs still required.** The formal and algebraic lift types
are parameters. The fields `patching` and `algebraize` require existence
and uniqueness over each compatible family. The [two-tail construction](wewers-tail-covers.md)
now gives the central and residual auxiliary covers, the completed
tame quotients and a lift of their generic splitting fields after
perfection of the residue fields. One must still construct the marked
tame $G$-covers over the original disks, compare their punctured
restrictions with the induced auxiliary cover, identify specialization
(23), glue, algebraize and recover the marked stable cover. The
[construction on one affine chart](wewers-affine-patching.md) leaves
Theorem 4.5 for special G-maps conditional in Lean.

For M23, `TwoTail` uses two boundaries. Its ordered coordinates, tame
action on the primitive coordinate, free new-tail scalings, and comparison
of frames by central and primitive restrictions remain inputs from §5.
The `forget` map to Nielsen classes and the marked reduction in
`Reduction` also require geometric constructions. From these inputs:

* `TwoTail.independent` proves that changing the new patch has no effect
  on the Nielsen class, by surjectivity of a finite free orbit map.
* `TwoTail.tags` chooses a reference frame in each fibre and encodes
  the two restrictions relative to it. Equality of the cover and these
  two restrictions forces equality of primitive patches.
* For a primitive twelfth root $z$, the exponents $6,3,9,4,8$ give five
  distinct positions. Lean proves the signature equations, harmonic
  value and 23rd-power action.
* `Reduction.patchData` first constructs `PatchCore` and applies
  `exhaust`. Consequently the Frobenius image has a representative.
  Taking its cross-ratio determines the target index. No action of
  Frobenius on individual framed lifts is needed. `Reduction.unique`
  then gives the unique simultaneous fixed point for the supplied actions.

### From the moment test to the group

[TailCertificate](../lean/M23/TailCertificate.lean) calls
[TailTensor](../lean/M23Native/TailTensor.lean) via `native_decide`.
This adds a compiler dependency isolated by the audit. It uses the
repository's Golay basis and generator, reconstructs the eleven orbits,
and checks the Frobenius cycle by closure and the nonzero scalar
Vandermonde square. The quotient calculation uses natural numbers for
the two field coordinates. The verifier checks the proposed derivative
quotients by multiplication. It computes the trace products and all ten
Taylor updates for the 80,730 sorted tuples at the three centres, using
the orientations in §7. The build reads no Python results.

[TailArithmetic](../lean/M23/TailArithmetic.lean) proves that decoding
the executable addition and multiplication gives field addition and
multiplication in characteristic 23 for any $i$ with $i^2=2i-5$.
[TailRecurrence](../lean/M23/TailRecurrence.lean) proves the one-slot
Euler identity for a formal root and the Taylor recurrence for each
row of the differential system, including order zero.
[TensorDescent](../lean/M23/TensorDescent.lean) proves that unit root
differences give injective five-variable evaluation even over a
nonreduced ring. It evaluates the divided differences, uses the heptad
intersection bound, and proves the weighted remainder vanishes from
its ten-jet. The resulting detector and an equivariant action on its
generic values give five-set preservation. With transitivity and the
order witness, `Interpolation.group` gives M23.

### Constructing the detector from a finite table

The main implication is now
[`Series.case_group`](../lean/M23/MomentRecurrence.lean).
For one of the three explicit polynomials and its specified expansion
centre, the inputs are a labelling of the fibre, a finite certificate
for that labelling, an action on the roots fixing the coefficient field
and parameter, transitivity, and an element whose order does not divide
253. The conclusion is equality with M23. The proof constructs the
interpolation data internally.

1. [TailCentres](../lean/M23/TailCentres.lean) verifies degree, monicity,
   and the identity $P=P'g$ for each polynomial. The three centres
   $1,i+4,2$ are nonzero when $i^2=2i-5$. Thus $P-t_0$ and $P'$ are
   coprime. Over an algebraically closed field of characteristic 23,
   `Case.exists_centre` gives a labelling by 23 distinct simple roots.
   The enumeration is arbitrary. Matching the executable orientation
   requires a particular labelling.
2. [HenselTails](../lean/M23/HenselTails.lean) lifts each simple root
   over $k[[s]]$ for $P(X)=s+t_0$. The lifted derivative is a unit.
   [MomentRecurrence](../lean/M23/MomentRecurrence.lean) derives the
   five-slot differential system by the product rule, then proves by
   induction that the finite table equals the series coefficients
   through order ten. Sorting preserves the exponent sum and the
   product in each heptad. Only the vanishing test needs sorted tuples.
3. [RootJets](../lean/M23/RootJets.lean) takes the actual quotient
   $k[[s]]/(s^{11})$. The Taylor vanishing region bounds the degrees
   of the truncated moment polynomials. Repeated division by X gives
   the layers of the divided difference. Layer j has degree at most
   $22-j$. The identity follows inductively from
   $P=X\operatorname{divX}(P)+P(0)$.
4. [MomentJets](../lean/M23/MomentJets.lean) distributes the five
   products of layers against the moments. It proves the truncated
   tensor identity, constructs the derivative product and shows that
   both have weight at most 110.
5. [WeightedReduction](../lean/M23/WeightedReduction.lean) proves the
   reduction lemma. If a root exponent is at least 23, remove 23 copies
   and substitute the relation. Each term adds at most 22 copies and
   has coefficient cost $23\deg(q_j)+j\leq23$. Induction on the sum
   of root exponents terminates even in the constant term, where the
   parameter degree may increase. The Vandermonde costs ten. Thus
   $\Delta B(B-D)$ has a remainder with coefficient degrees at most
   ten. The earlier split evaluation and jet argument now apply.
   The same bounded expression gives equivariance from the action on
   roots and the fixed parameter.

**Two distinct computations.** The original `tensor_check` returns
`some true`. Interpreting that particular cyclic trace implementation as
a `Series.Certificate` remains open. The [direct proof](tail-monodromy.md)
checks four labelled fibres with different centres, verifies their
one-slot divisions and heptad sums and derives `Series.Pass` from all
ten updates and the sorted vanishing tests. It needs one separate
compiled evaluation. It does not use `tensor_check`.

[CentreAction](../lean/M23/Wewers/CentreAction.lean) transports the
interpolation result to the polynomial splitting field. A ramified
series gives an order witness. [PowerBaseChange](../lean/M23/Wewers/PowerBaseChange.lean)
transfers preservation to the actual quotient and proves existence of
an element of order 5. [Result](../lean/M23/Monodromy/Result.lean)
identifies both the quotient group and its generic Witt lift with
$M_{23}$, including their actions on the same labels.

### The central differential and affine patching

[CentralDatum](../lean/M23/CentralDatum.lean) supplies an explicit
Kummer function. Let $d=11-h$, take $r=b^{23}$, and for each square z
in the prime field let $n_z$ be the integer representative of $z^h$.
Then $r^{11}=b$ and $r^d=1$. Put

$$
U=\frac{\prod_z(x-z)^{n_z}}{\prod_z(x-rz)^{n_z}}.
$$

For a derivation with $D(x)=1$ killing the primitive twelfth root used
to label the five positions, `Central.central` proves the formula of
§4 for $D(U)/U$ away from the poles. The finite Fourier sum in
`Central.fourier` isolates the exponent $10-d$. The logarithmic
derivative is therefore verified without an assumption on residues
implying logarithmicity.

[AffinePatch](../lean/M23/AffinePatch.lean) proves a gluing theorem
for a Noetherian ring R with a non-zero-divisor t. For the t-adic
completion $\widehat R$ the square with the two localizations gives

$$
R \simeq R[1/t]\times_{\widehat R[1/t]}\widehat R
$$

in the sense of the universal property on elements and ring maps.
Completion preserves injectivity of multiplication by t. Reducing
modulo $t^n$ detects divisibility of a numerator by $t^n$, so one can
clear denominators and recover a unique global section.
`Affine.glueHom` applies this to morphisms from a given affine source
to an affine target.

[Effective source patching](../lean/M23/Wewers/Effective.lean) now
constructs the finite source algebra from a finite open piece, a finite
complete piece with regular parameter and a specified isomorphism on
their overlap. Both projections recover the prescribed restrictions.
Flatness of both pieces gives a finite projective source.
[Coefficient-adic patching](../lean/M23/Wewers/Formal.lean) lifts a
closed boundary over its own formally étale base and constructs complete
finite pairs, under the [closed-fibre and regularity conditions](wewers-affine-patching.md).
The two parameters serve different purposes. The chart parameter is
inverted on the punctured disk. The coefficient parameter defines the
family's thickenings. Neither local result supplies an unconditional
instance of `Reduction`.
