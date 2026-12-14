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

end M23.Kit
