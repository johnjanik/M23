/-
Vectors over `𝔽₂` as natural numbers.

A vector of length at most 23 is stored as the number whose bit `i` is its `i`-th
coordinate; a subset of the 23 points is stored as the mask of its indicator vector.  As
in `M23.Kit.Code`, the functions here are what the kernel evaluates in the finite checks
on the Golay code; `M23.Kit.Bits` proves what they compute.
-/
import M23.Kit.Code

namespace M23.Kit

/-- Bit `i` of `m`. -/
def tb (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- `packBits f k acc` has the bits `f 0, …, f (k-1)`, followed by the bits of `acc`. -/
def packBits (f : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => packBits f k (Nat.add (Nat.shiftLeft acc 1) (cond (f k) 1 0))

/-- The image of the set with mask `m` under the permutation whose inverse has code `y`:
bit `i` of the result is bit `y i` of `m`. -/
def actMask (y m : Nat) : Nat := packBits (fun i => tb m (ap y i)) 23 0

/-- The number of bits set among the first `k`. -/
def popc (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.add (popc m k) (cond (tb m k) 1 0)

/-- The sum of the entries of a list selected by the bits of `x` (bit 0 selects the
head).  Sums of vectors over `𝔽₂` are exclusive ors of masks. -/
def comb : List Nat → Nat → Nat
  | [], _ => 0
  | b :: L, x => Nat.xor (cond (tb x 0) b 0) (comb L (Nat.shiftRight x 1))

/-- The list `m, f m, f² m, …` with `k` terms, where `f` is the action on masks of the
permutation whose inverse has code `y`. -/
def shifts (y : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => m :: shifts y k (actMask y m)

/-- Bit `i` of `sfx y k` is the sum of the bits `i + 1, …, i + k` of `y`. -/
def sfx (y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.xor (Nat.shiftRight y (k + 1)) (sfx y k)

/-! ### Triples of masks

The functions below are used for the action of complex conjugation on parabolic cocycles
of a triple (`M23.ConjCohomology`).  A cocycle is a triple of vectors. -/

/-- Triples of masks. -/
abbrev M3 := Nat × Nat × Nat

/-- The sum of two triples. -/
def xor3 (a b : M3) : M3 := (Nat.xor a.1 b.1, Nat.xor a.2.1 b.2.1, Nat.xor a.2.2 b.2.2)

/-- Equality of triples. -/
def eq3 (a b : M3) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2

/-- The triple `(gⱼ vⱼ + vⱼ)`, where `y` holds the codes of the inverses of the `gⱼ`. -/
def difM (y v : M3) : M3 :=
  (Nat.xor (actMask y.1 v.1) v.1, Nat.xor (actMask y.2.1 v.2.1) v.2.1,
    Nat.xor (actMask y.2.2 v.2.2) v.2.2)

/-- The cocycle relation `c₀ + g₀ c₁ + g₀ g₁ c₂`. -/
def relM (y c : M3) : Nat :=
  Nat.xor (Nat.xor c.1 (actMask y.1 c.2.1)) (actMask y.1 (actMask y.2.1 c.2.2))

/-- Conjugation of a triple: `(u₀ c₀, u₁ c₂, u₂ c₁)`, where `u` holds the codes of the
inverses of the permutations `gⱼ x⁻¹`. -/
def conjM (u c : M3) : M3 := (actMask u.1 c.1, actMask u.2.1 c.2.2, actMask u.2.2 c.2.1)

/-- `Φ z + z` for the cocycle `z` with primitives `v`. -/
def phi1M (y u v : M3) : M3 := xor3 (conjM u (difM y v)) (difM y v)

/-- The value on the triple `c` of the linear form given by the triple `μ`. -/
def pairM (μ c : M3) : Nat :=
  Nat.mod (Nat.add (Nat.add (popc (Nat.land μ.1 c.1) 23) (popc (Nat.land μ.2.1 c.2.1) 23))
    (popc (Nat.land μ.2.2 c.2.2) 23)) 2

/-- The sum of the `gⱼ⁻¹ μⱼ + μⱼ`, where `f` holds the codes of the `gⱼ`.  The linear form
of `μ` vanishes on coboundaries when this is zero. -/
def coM (f μ : M3) : Nat :=
  Nat.xor (Nat.xor (Nat.xor (actMask f.1 μ.1) μ.1) (Nat.xor (actMask f.2.1 μ.2.1) μ.2.1))
    (Nat.xor (actMask f.2.2 μ.2.2) μ.2.2)

/-- The three masks have even weight. -/
def even3 (μ : M3) : Bool :=
  Nat.beq (Nat.mod (popc μ.1 23) 2) 0 && Nat.beq (Nat.mod (popc μ.2.1 23) 2) 0 &&
    Nat.beq (Nat.mod (popc μ.2.2 23) 2) 0

/-- The default entry of a list of fixed classes. -/
def dF : M3 × Nat × M3 := ((0, 0, 0), 0, (0, 0, 0))

/-- The default entry of a list of classes in the image. -/
def dR : M3 × M3 := ((0, 0, 0), (0, 0, 0))

/-- The tests on a list of entries `(w, a, μ)`, with primitives `v = p w`: the triple
`z = dif v` satisfies the cocycle relation, `Φ z + z` is the coboundary of `a`, the linear
form of `μ` is even and vanishes on coboundaries, and the forms are dual to the cocycles. -/
def fixOK (y f u : M3) (p : M3 → M3) (L : List (M3 × Nat × M3)) : Bool :=
  (List.range L.length).all fun i =>
    Nat.beq (relM y (difM y (p (L.getD i dF).1))) 0 &&
    eq3 (phi1M y u (p (L.getD i dF).1))
      (difM y ((L.getD i dF).2.1, (L.getD i dF).2.1, (L.getD i dF).2.1)) &&
    even3 (L.getD i dF).2.2 && Nat.beq (coM f (L.getD i dF).2.2) 0 &&
    (List.range L.length).all fun j =>
      Nat.beq (pairM (L.getD j dF).2.2 (difM y (p (L.getD i dF).1))) (cond (Nat.beq i j) 1 0)

/-- The tests on a list of entries `(w, μ)`, with primitives `v = p w`: the triple
`z = dif v` satisfies the cocycle relation, the linear form of `μ` is even and vanishes on
coboundaries, and the forms are dual to the triples `Φ z + z`. -/
def ranOK (y f u : M3) (p : M3 → M3) (L : List (M3 × M3)) : Bool :=
  (List.range L.length).all fun i =>
    Nat.beq (relM y (difM y (p (L.getD i dR).1))) 0 &&
    even3 (L.getD i dR).2 && Nat.beq (coM f (L.getD i dR).2) 0 &&
    (List.range L.length).all fun j =>
      Nat.beq (pairM (L.getD j dR).2 (phi1M y u (p (L.getD i dR).1))) (cond (Nat.beq i j) 1 0)

/-- The triple of combinations of a list of masks with the given coordinates. -/
def comb3 (B : List Nat) (x : M3) : M3 := (comb B x.1, comb B x.2.1, comb B x.2.2)

/-! ### Orbits on masks

An orbit of a group of permutations on subsets of the 23 points is certified by a list of
entries `(mask, parent, generator)` (`M23.Centralizer`). -/

/-- The default entry of an orbit tree. -/
def dO : Nat × Nat × Nat := (0, 0, 0)

/-- The masks of an orbit tree. -/
def treeMasks (T : List (Nat × Nat × Nat)) : List Nat := T.map fun e => e.1

/-- The list of masks `L` is closed under the generators `G`. -/
def orbClosed (G : List Pair) (L : List Nat) : Bool :=
  G.all fun e => L.all fun m => memNat (actMask e.2 m) L

/-- Each entry `(m, p, k)` of `T` after the first is the image, under the generator with
index `k`, of the mask of the entry at the earlier position `p`. -/
def orbTree (G : List Pair) (T : List (Nat × Nat × Nat)) : Bool :=
  (List.range T.length).all fun i =>
    Nat.beq i 0 ||
      (Nat.blt (T.getD i dO).2.1 i && Nat.blt (T.getD i dO).2.2 G.length &&
        Nat.beq (T.getD i dO).1
          (actMask (G.getD (T.getD i dO).2.2 idPair).2 (T.getD (T.getD i dO).2.1 dO).1))

/-- The entries of a list of numbers are distinct. -/
def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !memNat a l && nodupB l

/-- The tests on an orbit tree: it is not empty, its masks are distinct, have fewer than
`23` bits and are closed under the generators, and it is a tree. -/
def orbOK (G : List Pair) (T : List (Nat × Nat × Nat)) : Bool :=
  Nat.blt 0 T.length && orbClosed G (treeMasks T) && orbTree G T &&
    (treeMasks T).all (fun m => Nat.blt m 8388608) && nodupB (treeMasks T)

end M23.Kit
