/-
The computations behind `M23.Transitive`.

`M23.Data.sylReps` lists one subgroup of order 23 of `M₂₃` from each orbit of the normalizer
of `⟨g₂⟩` on the subgroups of order 23 other than `⟨g₂⟩`.  This file defines, on codes, the
label of a subgroup of order 23 and the list of labels of an orbit, and has the kernel
check for each of the 163 orbits that

* `⟨g₂⟩` is not in it,
* its length is as listed (for an orbit of full length 253: the subgroup itself does not
  occur a second time; for the four short orbits: the first 23 entries are distinct),
* its least label is the listed one,

and that the 163 least labels are distinct.  `M23.Transitive` says what this means.
-/
import M23.Normalizer
import M23.Centralizer
import M23.Data.Transitive

namespace Mathieu

open M23.Kit M23.Data

/-! ### The computation on codes -/

/-- The image of the point `0` under `g₂`. -/
def p1 : ℕ := ap c2 0

/-- The number with base 32 digits `u₀, …, u_m`, where `u₀ = q` and `u_{j+1}` is the image
of `u_j` under the map coded by `y`.  (The recursions of this file are written with
`Nat.rec`, which the kernel evaluates much faster than a compiled recursive definition.) -/
noncomputable def packU (y q m : ℕ) : ℕ :=
  Nat.rec q (fun j P => Nat.add P (Nat.shiftLeft (ap y (ap P j)) (Nat.mul 5 (Nat.succ j)))) m

/-- The largest `j` with `1 ≤ j ≤ m` whose digit in `U` is `t`, or `0` if there is none. -/
noncomputable def findK (U t m : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => bif Nat.beq (ap U (Nat.succ j)) t then Nat.succ j else ih) m

/-- The number `F 0 * 32^(m-1) + … + F (m-1)`. -/
noncomputable def packA (F : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => Nat.add (Nat.shiftLeft acc 5) (F i)) m

/-- The number made of `n (u_{k j})`, `j = 0, …, 22`, indices modulo 23. -/
noncomputable def markEnd (n U k : ℕ) : ℕ :=
  packA (fun j => ap n (ap U (Nat.mod (Nat.mul k j) 23))) 23

noncomputable def markFin (n U t : ℕ) : ℕ := markEnd n U (findK U t 22)

/-- A label for the subgroup `n ⟨y⟩ n⁻¹`, where `e` is the pair of `n` and `y` is a cycle
through all the points: the number made of `0, w 0, w² 0, …` for the generator `w` of that
subgroup with `w 0 = g₂ 0`.  Neither the conjugate nor its powers are computed: with
`u_j = y^j (n⁻¹ 0)` and `u_k = n⁻¹ (g₂ 0)` one has `w^j 0 = n (u_{k j})`. -/
noncomputable def markLabel (e : Pair) (y : ℕ) : ℕ :=
  markFin e.1 (packU y (ap e.2 0) 22) (ap e.2 p1)

/-- The eleven permutations that fix `0`, normalize `⟨g₂⟩` and lie in `M₂₃`: they
conjugate `g₂` to `g₂ ^ k` for `k` a nonzero square modulo 23. -/
def muSq : List Pair := [0, 1, 2, 3, 5, 7, 8, 11, 12, 15, 17].map fun j => muL.getD j idPair

/-- The normalizer of `⟨g₂⟩` in `M₂₃`: the products `g₂ ^ i * μ`. -/
def n0L : List Pair :=
  muSq.flatMap fun e => (List.range 23).map fun i => mulPair (powCode c2 i, powCode c2inv i) e

/-- The labels of the conjugates of `⟨y⟩` under the normalizer. -/
noncomputable def orbL (y : ℕ) : List ℕ := n0L.map fun e => markLabel e y

/-- The label of `⟨g₂⟩`. -/
noncomputable def lab2 : ℕ := markLabel idPair c2

/-- The product `a ^ e₀ * b ^ e₁ * a ^ e₂ * …` of alternating powers. -/
def evalW (a b : ℕ) : List ℕ → ℕ
  | [] => idCode
  | e :: rest => comp (powCode a e) (evalW b a rest)

/-- The least entry of a list, starting from `m`. -/
def minL : List ℕ → ℕ → ℕ
  | [], m => m
  | x :: l, m => minL l (bif Nat.blt x m then x else m)

/-- The least entry of a list: a label for an orbit that does not depend on the order. -/
noncomputable def labelOf (O : List ℕ) : ℕ := minL O (O.headD 0)

/-- The tests on the orbit `O` of length `s`: `⟨g₂⟩` is not in it, and its first `s`
entries are distinct.  For an orbit of full length `253` it is enough that the first
entry, which belongs to the identity, does not occur again. -/
noncomputable def orbitOK (s : ℕ) (O : List ℕ) : Bool :=
  !memNat lab2 O &&
    (bif Nat.beq s 253 then !memNat (O.headD 0) O.tail else nodupB (O.take s))

/-- The tests on one entry of `sylReps`: those of `orbitOK`, and the least label of the
orbit is the listed one. -/
noncomputable def repOK (r : Pair × ℕ × List ℕ × ℕ) : Bool :=
  orbitOK r.2.1 (orbL r.1.1) && Nat.beq (labelOf (orbL r.1.1)) r.2.2.2

/-- The labels of `40320` subgroups of order 23. -/
noncomputable def markedL : List ℕ :=
  lab2 :: sylReps.flatMap fun r => (orbL r.1.1).take r.2.1

/-! ### The checks -/

/-- Among the 22 permutations fixing `0` and normalizing `⟨g₂⟩`, those in `M₂₃` are in
`muSq`. -/
theorem musq_check :
    (List.range 22).all (fun j =>
      !sift chain (muL.getD j idPair).1 || memPair (muL.getD j idPair) muSq) = true := by
  decide +kernel

/-- The entries of `n0L` are pairs, lie in `M₂₃`, and conjugate `g₂` to a nontrivial
power of `g₂`. -/
theorem n0L_check :
    n0L.all (fun e => isInvPair e.1 e.2 && sift chain e.1 &&
      memNat (conjBy e c2) ((List.range 22).map fun j => powCode c2 (j + 1))) = true := by
  decide +kernel

theorem n0L_nodup : nodupB (n0L.map Prod.fst) = true := by decide +kernel

theorem n0L_length : n0L.length = 253 := by decide +kernel

theorem n0L_head : n0L.head? = some idPair := by decide +kernel

/-- Each listed generator is a pair, lies in `M₂₃`, has order dividing 23, sends `0` to
`g₂ 0`, and its word is `g₁`. -/
theorem sylReps_check :
    sylReps.all (fun r => isInvPair r.1.1 r.1.2 && sift chain r.1.1 &&
      Nat.beq (powCode r.1.1 23) idCode && Nat.beq (ap r.1.1 0) p1 &&
      Nat.beq (evalW c2 r.1.1 r.2.2.1) c1) = true := by
  decide +kernel

theorem sylReps_length : sylReps.length = 163 := by decide +kernel

/-- The listed least labels are distinct. -/
theorem sylLabels_nodup : nodupB (sylReps.map fun r => r.2.2.2) = true := by decide +kernel

theorem markedL_length : markedL.length = 40320 := by decide +kernel

/-! The orbits, 21 at a time.  The kernel keeps what it has evaluated until the end of a
declaration, so one declaration for all 163 orbits would need about 7 GB. -/

theorem orb_chunk0 : ((sylReps.drop (21 * 0)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk1 : ((sylReps.drop (21 * 1)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk2 : ((sylReps.drop (21 * 2)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk3 : ((sylReps.drop (21 * 3)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk4 : ((sylReps.drop (21 * 4)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk5 : ((sylReps.drop (21 * 5)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk6 : ((sylReps.drop (21 * 6)).take 21).all repOK = true := by decide +kernel
theorem orb_chunk7 : ((sylReps.drop (21 * 7)).take 21).all repOK = true := by decide +kernel

end Mathieu
