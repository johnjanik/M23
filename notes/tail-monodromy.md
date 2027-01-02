# The labelled Mathieu action on the four generic tails

[Theorem file](../lean/M23/Monodromy/Result.lean) · [Axiom guards](../lean/M23/Monodromy/Audit.lean) · [Geometric checklist](geometric-acceptance.md)

Let $k$ be an algebraically closed field of characteristic 23. For each
[tail equation](../lean/M23/Wewers/TailEquations.lean) put $f=QH^n$.
The quotient $y^n=Q(x)$, $yH(x)=T$ has eliminant $f(x)-T^n$.
Write $F=k(T)$ and let $L$ be its splitting field.

**Result.** In the namespace `Mathieu.LocalTails.Tail`, `lifted_action`
proves [ActionWitness](../lean/M23/Wewers/ActionWitness.lean) for each tail.
One labelling of the 23 geometric sheets identifies the image of
$\operatorname{Gal}(L/F)$ with the repository's permutation group $M_{23}$.
For $W_D=W(D^{\mathrm{perf}})$ the same labelling gives an isomorphism

$$
M_{23}\simeq
\operatorname{Aut}_{\operatorname{Frac}(W_F)}(\operatorname{Frac}(W_L)).
$$

Lean proves the action formula on every lifted root.
`two_tail_actions` gives both results for every position of the
[same central model](wewers-tail-covers.md), taking $k$ to be the
algebraic closure of its residue field. The model exists by construction.
No monodromy, labelling or order premise is left to the caller.

## Root labels and the five-set relation

First use the independent parameter $t$ in $f(x)=t$. The columns $c,e$
record a root of $f$ and its multiplicity for a separate order argument.

| Tail | $n$ | Ordinary centre $t_0$ | $c$ | $e$ |
|---|---:|---:|---:|---:|
| `prim7` | 1 | 10 | 0 | 2 |
| `prim8` | 2 | 6 | 1 | 2 |
| `new14` | 2 | 7 | 0 | 2 |
| `new15` | 3 | 21 | 0 | 3 |

The search for labels aligned the Frobenius cycles of ordinary fibres
with a permutation of the Golay points and tested candidate orderings
by low moments. Only the [explicit data](../lean/M23/Monodromy/Data.lean)
enter the proof. Choose any $u\in k$ with $u^5=u+2$. Interpret each
five-coordinate entry as $a+bu+cu^2+du^3+eu^4$.
[Points](../lean/M23/Monodromy/Points.lean) checks all root equations
and a unit test for the product of pairwise differences. Since
$f=Gf'$ and $t_0\ne0$, the 23 roots are simple. Lift each to a series
$r_j$ at $t=t_0+z$.

A five-set satisfies the relation if it lies in a Golay heptad.
For $d\in\{0,\ldots,22\}^5$ form the moment

$$
M_d(z)=\sum_{B\text{ heptad}}\prod_{i=1}^5
\left(\sum_{j\in B} r_j(z)^{d_i}\right).
$$

[Seed](../lean/M23/Monodromy/Seed.lean) identifies the list of 253 masks
with the design and proves the formula for $M_d(0)$.
[Division](../lean/M23/Monodromy/Division.lean) verifies $f=Gf'$ and
$(X^a)'G=A_a+fB_a$ for all 23 exponents. Write $A,B$ for the induced
operators summing over the five slots. With $m_i=[z^i]M$ and $m_{-1}=0$,
the ten steps obey

$$
t_0(i+1)m_{i+1}=(A+t_0B-iI)m_i+B m_{i-1}
\qquad(0\le i<10).
$$

The [evaluator](../lean/M23Native/MarkedMoments.lean) checks the entire
initial value in five coordinates, each transition by multiplication,
and all required zeros $[z^i]M_d=0$ for $i<11$ and $\sum d_j<23i$.
It visits all $\binom{27}{5}=80{,}730$ weakly decreasing tuples per tail.
[Verify](../lean/M23/Monodromy/Verify.lean) proves agreement by induction
because $t_0(i+1)$ is a unit. The lookup key and moment are invariant
under reordering, so this proves `Series.Pass` on all tuples. A collision
could force two entries to agree, but could never omit an equation.

[CentreAction](../lean/M23/Wewers/CentreAction.lean) embeds the polynomial
splitting field into the fraction field of the series ring. The roots
there give the labelling. It applies the existing interpolation proof
and transports the numerator evaluations through the embedding. This
avoids assuming that a Galois automorphism acts on the whole series ring.
[PowerBaseChange](../lean/M23/Wewers/PowerBaseChange.lean) proves that one
bijection of root sets intertwines every new automorphism with a restriction
of an old one. Thus `five_preserved` on the actual quotient follows before
any group recognition.

## An order witness without assuming the desired group

For the polynomial cover write $f=(X-c)^e q$ with $q(c)\ne0$.
[RamifiedSheet](../lean/M23/Wewers/RamifiedSheet.lean) lifts a root of
$v^e q(c+sv)=1$. The resulting $x=c+sv$ solves $f(x)=s^e$ with nonzero
linear coefficient. [SeriesRotation](../lean/M23/Wewers/SeriesRotation.lean)
extends $s\mapsto\zeta_e s$ to an algebraic closure and restricts to the
splitting field. It fixes $t=s^e$, but after 253 rotations the linear
coefficient still changes since $e\nmid253$. Irreducibility gives
transitivity. The existing [recognition theorem](../lean/M23/LocalTails.lean)
now identifies the polynomial group with $M_{23}$.

A rotation need not survive $t=T^n$. The splitting-field tower instead gives

$$
10{,}200{,}960\mid n\,|\operatorname{Gal}(L/F)|.
$$

Since $5\nmid n$, Cauchy's theorem supplies an element of order 5.
This is `generic_order`, including $g^{253}\ne1$. Transitivity of the actual
quotient and `five_preserved` now discharge the hypotheses of
[recognize_lift](../lean/M23/Wewers/TailMonodromy.lean).
After recognition one can specify an element by its permutation.
`lifted_involution` exhibits the automorphism acting by the fixed generator
$g_1$ on all 23 lifted sheets and proves its order is 2 and its 253rd
power is nonidentity. In the [one-based notation](../lean/M23/Group.lean)
of the generators, this automorphism acts as

$$
(1\ 11)(2\ 23)(3\ 8)(4\ 16)(5\ 21)(7\ 20)(15\ 19)(18\ 22).
$$

## Checks and limits

- [Negative control](../lean/M23/Monodromy/Negative.lean) swaps labels 0
  and 1 for `prim7`. All 23 root equations and distinctness survive. At
  $d=(1,1,1,1,1)$ the second coordinate of the seed is 20. Every scalar
  has second coordinate zero. Lean proves the check returns false using
  only the standard axioms.
- [Evaluation](../lean/M23/Monodromy/Evaluation.lean) uses one
  `native_decide` for the four positive tests. The specialized results
  therefore trust the Lean compiler. The proof from the Boolean test
  to the action in [Recognition](../lean/M23/Monodromy/Recognition.lean)
  uses only the standard axioms. The older three-polynomial `tensor_check`
  is independent. No Python or external certificate is read at build time.
- Rebuild with `cd lean && lake build M23.Monodromy.Audit`. The
  [full checklist](geometric-acceptance.md#reproduction-and-limits)
  checks the exact set of declarations using the compiled evaluation.
- For an independent replay, install NumPy and SciPy as pinned in
  [requirements.txt](../scripts/tails/requirements.txt) and run
  `python3 scripts/tails/marked_moments.py` from the repository root.
  [This script](../scripts/tails/marked_moments.py) takes only the proposed
  root labels from the Lean tables. It regenerates the heptads from the
  code basis and recomputes the matrices by polynomial division. All four
  cases passed. For the transposition it recovers $(5,20,11,2,17)$.
- [Inertia at infinity](inertia-at-infinity.md) is computed on the
  characteristic-23 closures before perfection. [`labelled_inertia`](../lean/M23/Monodromy/Infinity.lean)
  uses the same labels as the Witt lift. Descent of the lift to the
  original disks, marked boundary identifications, patching and
  algebraization remain open.
