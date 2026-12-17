/-
The Molien table [GM, Proposition 8.1 (iii), Table 7].

The homogeneous `M₂₃`-invariant polynomials of degree `d` in `ℚ[x₀, …, x₂₂]` form a space of
dimension `1, 1, 2, 3, 5, 8, 14, 23, 40, 67, 116, 202, 361` for `d = 0, …, 12`
(`finrank_invariants_table`).

* `finrank_invariants`: the dimension is the number of orbits of `M₂₃` on the monomials of
  degree `d` (the orbit sums are a basis).
* `card_orbits_mul`: by Burnside's lemma, `|M₂₃|` times that number is the sum over `M₂₃` of the
  number of monomials of degree `d` fixed by each element.
* `fixCnt_of_mem`: that number depends only on the cycle type (`fixCnt_eq_of_cycleType`); for
  each of the twelve cycle types it is computed on a representative whose cycles are blocks of
  consecutive points (`fixCnt_blocks`), as the number of solutions of `∑ ℓⱼ eⱼ = d` over the
  cycle lengths `ℓⱼ` (`dp_spec`).
* The number of elements of each cycle type is [GM, Table 1], the compiled census.

So the table depends on the compiled count `census_eq`; everything else is checked by the
kernel.
-/
import M23.Census
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Mathieu

open M23.Kit M23.Native Finset

/-! ### Solutions of `∑ wⱼ eⱼ = d` -/

/-- The number of `e : Fin k → ℕ` with `∑ wⱼ eⱼ = d`. -/
def wcount {k : ℕ} (w : Fin k → ℕ) (d : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => range (d + 1)).filter fun e => ∑ j, w j * e j = d).card

theorem wcount_zero (w : Fin 0 → ℕ) (d : ℕ) : wcount w d = if d = 0 then 1 else 0 := by
  unfold wcount
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext e
    simp only [mem_filter, Fintype.mem_piFinset, Finset.univ_eq_empty, sum_empty,
      mem_singleton, IsEmpty.forall_iff, true_and, h]
    exact ⟨fun _ => funext fun i => i.elim0, fun _ => trivial⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    simpa using Ne.symm h

theorem wcount_succ {k : ℕ} (w : Fin (k + 1) → ℕ) (hw : ∀ j, 1 ≤ w j) (d : ℕ) :
    wcount w d = ∑ a ∈ range (d / w 0 + 1), wcount (Fin.tail w) (d - w 0 * a) := by
  unfold wcount
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun e _ => ⟨e 0, Fin.tail e⟩) (fun p _ => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at he
    obtain ⟨-, hs⟩ := he
    rw [Fin.sum_univ_succ] at hs
    have h0 : w 0 * e 0 ≤ d := by omega
    have h0' : e 0 ≤ d / w 0 := (Nat.le_div_iff_mul_le (hw 0)).mpr (by rw [mul_comm]; exact h0)
    rw [mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset]
    refine ⟨show e 0 < d / w 0 + 1 by omega, fun j => ?_, ?_⟩
    · have h1 : w j.succ * e j.succ ≤ ∑ i : Fin k, w i.succ * e i.succ :=
        Finset.single_le_sum (f := fun i => w i.succ * e i.succ) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : e j.succ ≤ w j.succ * e j.succ := Nat.le_mul_of_pos_left _ (hw _)
      rw [mem_range]
      show e j.succ < d - w 0 * e 0 + 1
      omega
    · show ∑ i : Fin k, w i.succ * e i.succ = d - w 0 * e 0
      omega
  · intro p hp
    simp only [mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨ha, hr, hs⟩ := hp
    have ha' : w 0 * p.1 ≤ d := by
      have := (Nat.le_div_iff_mul_le (hw 0)).mp (Nat.lt_succ_iff.mp ha)
      rw [mul_comm]
      exact this
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have : p.1 ≤ w 0 * p.1 := Nat.le_mul_of_pos_left _ (hw 0)
        omega
      · simp only [Fin.cons_succ]
        have := hr j
        omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have : ∑ i : Fin k, w i.succ * p.2 i = d - w 0 * p.1 := hs
      omega
  · intro e _
    simp
  · intro p _
    simp

/-- One step of the count: from the counts for the lengths `L` to those for `ℓ :: L`, in
degrees `0, …, D`. -/
def dpStep (D ℓ : ℕ) (o : List ℕ) : List ℕ :=
  (List.range (D + 1)).map fun n => ∑ a ∈ range (n / ℓ + 1), o.getD (n - ℓ * a) 0

/-- The counts of solutions of `∑ ℓⱼ eⱼ = n`, `n = 0, …, D`, for the lengths `L`. -/
def dp (D : ℕ) : List ℕ → List ℕ
  | [] => 1 :: List.replicate D 0
  | ℓ :: L => dpStep D ℓ (dp D L)

/-- The weights given by a list. -/
def wL (L : List ℕ) : Fin L.length → ℕ := fun j => L[j]

theorem getD_map_range' {α : Type*} (f : ℕ → α) {n k : ℕ} (hk : k < n) (a : α) :
    ((List.range n).map f).getD k a = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem dp_spec (D : ℕ) :
    ∀ L : List ℕ, (∀ ℓ ∈ L, 1 ≤ ℓ) → ∀ n ≤ D, (dp D L).getD n 0 = wcount (wL L) n
  | [], _, n, _ => by
    rw [wcount_zero]
    cases n with
    | zero => rfl
    | succ n => simp [dp]
  | ℓ :: L, hL, n, hn => by
    rw [dp, dpStep, getD_map_range' _ (by omega),
      wcount_succ (wL (ℓ :: L)) (fun j => hL _ (List.getElem_mem _)) n]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dp_spec D L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ (by omega)]
    rfl

/-! ### Monomials fixed by a permutation -/

/-- The exponent vectors of the monomials of degree `d` in 23 variables. -/
abbrev mons (d : ℕ) : Finset (Fin 23 → ℕ) := Finset.Nat.antidiagonalTuple 23 d

theorem mem_mons {d : ℕ} {m : Fin 23 → ℕ} : m ∈ mons d ↔ ∑ i, m i = d :=
  Finset.Nat.mem_antidiagonalTuple

/-- The number of monomials of degree `d` fixed by `σ`. -/
def fixCnt (d : ℕ) (σ : P23) : ℕ := ((mons d).filter fun m => ∀ i, m (σ i) = m i).card

theorem fixCnt_conj (d : ℕ) (σ π : P23) : fixCnt d (π * σ * π⁻¹) = fixCnt d σ := by
  unfold fixCnt
  refine Finset.card_bij' (fun m _ => m ∘ ⇑π) (fun m _ => m ∘ ⇑π⁻¹) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_mons] at hm ⊢
    refine ⟨?_, fun i => ?_⟩
    · rw [← hm.1]
      exact Equiv.sum_comp π m
    · have := hm.2 (π i)
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
      exact this
  · intro m hm
    simp only [mem_filter, mem_mons] at hm ⊢
    refine ⟨?_, fun i => ?_⟩
    · rw [← hm.1]
      exact Equiv.sum_comp π⁻¹ m
    · simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply]
      exact hm.2 _
  · intro m _
    funext i
    simp
  · intro m _
    funext i
    simp

theorem fixCnt_eq_of_cycleType {σ τ : P23} (h : σ.cycleType = τ.cycleType) (d : ℕ) :
    fixCnt d σ = fixCnt d τ := by
  obtain ⟨π, hπ⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr h)
  rw [← hπ, fixCnt_conj]

/-- For a permutation whose cycles are blocks of consecutive points, the fixed monomials are
those whose exponents are constant on the blocks. -/
theorem fix_iff_const {σ : P23} {K : ℕ} {b : Fin 23 → Fin K} (hb : ∀ i, b (σ i) = b i)
    (hmono : Monotone b)
    (hstep : ∀ i : Fin 23, ∀ h : i.val + 1 < 23, b ⟨i.val + 1, h⟩ = b i → σ i = ⟨i.val + 1, h⟩)
    (m : Fin 23 → ℕ) : (∀ i, m (σ i) = m i) ↔ ∀ i j, b i = b j → m i = m j := by
  constructor
  · intro hm
    have key : ∀ n : ℕ, ∀ i j : Fin 23, j.val = i.val + n → b i = b j → m i = m j := by
      intro n
      induction n with
      | zero =>
        intro i j hij _
        rw [Fin.ext (by omega : i.val = j.val)]
      | succ n ih =>
        intro i j hij hbij
        have h1 : i.val + 1 < 23 := by omega
        have hle1 : b i ≤ b ⟨i.val + 1, h1⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
        have hle2 : b ⟨i.val + 1, h1⟩ ≤ b j := hmono (Fin.mk_le_mk.mpr (by omega))
        have hbi : b ⟨i.val + 1, h1⟩ = b i := le_antisymm (hbij ▸ hle2) hle1
        have hmi : m ⟨i.val + 1, h1⟩ = m i := by
          rw [← hstep i h1 hbi]
          exact hm i
        rw [← hmi]
        exact ih _ j (by simp only; omega) (hbi.trans hbij)
    intro i j hij
    rcases le_total i j with h | h
    · exact key (j.val - i.val) i j (by have := Fin.le_def.mp h; omega) hij
    · exact (key (i.val - j.val) j i (by have := Fin.le_def.mp h; omega) hij.symm).symm
  · intro hc i
    exact hc _ _ (hb i)

theorem sum_comp_blocks {K : ℕ} (b : Fin 23 → Fin K) (e : Fin K → ℕ) :
    ∑ i, e (b i) = ∑ j, (univ.filter fun i => b i = j).card * e j := by
  rw [← Finset.sum_fiberwise univ b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => e j) (fun i hi => by rw [(mem_filter.mp hi).2]),
    sum_const, smul_eq_mul]

/-- **Fixed monomials of a permutation by blocks**: their number is the number of solutions of
`∑ ℓⱼ eⱼ = d` over the block lengths `ℓⱼ`. -/
theorem fixCnt_blocks {σ : P23} {K : ℕ} (b : Fin 23 → Fin K) (r : Fin K → Fin 23)
    (hb : ∀ i, b (σ i) = b i) (hmono : Monotone b)
    (hstep : ∀ i : Fin 23, ∀ h : i.val + 1 < 23, b ⟨i.val + 1, h⟩ = b i → σ i = ⟨i.val + 1, h⟩)
    (hr : ∀ j, b (r j) = j) (d : ℕ) :
    fixCnt d σ = wcount (fun j => (univ.filter fun i => b i = j).card) d := by
  unfold fixCnt wcount
  simp_rw [fix_iff_const hb hmono hstep]
  refine Finset.card_bij' (fun m _ => m ∘ r) (fun e _ => e ∘ b) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_mons] at hm
    obtain ⟨hs, hc⟩ := hm
    have hcomp : ∀ i, m (r (b i)) = m i := fun i => hc _ _ (hr (b i))
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, Function.comp_apply]
    refine ⟨fun j => ?_, ?_⟩
    · have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (r j))
      omega
    · rw [← sum_comp_blocks b (fun j => m (r j))]
      simp only [hcomp, hs]
  · intro e he
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at he
    simp only [mem_filter, mem_mons, Function.comp_apply]
    refine ⟨?_, fun i j hij => by rw [hij]⟩
    rw [sum_comp_blocks b e]
    exact he.2
  · intro m hm
    simp only [mem_filter] at hm
    funext i
    exact hm.2 _ _ (hr (b i))
  · intro e _
    funext j
    simp [hr]

/-! ### Representatives of the twelve cycle types -/

/-- For consecutive blocks of lengths `L`, the first one starting at `s` and numbered `j`: the
block of the point `i`, and the image of `i`, the next point of its block, cyclically. -/
def blkAux : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, j, i => (j, i)
  | ℓ :: L, s, j, i =>
    if i < s + ℓ then (j, if i + 1 < s + ℓ then i + 1 else s) else blkAux L (s + ℓ) (j + 1) i

/-- The preimage of `i`. -/
def blkInvAux : List ℕ → ℕ → ℕ → ℕ
  | [], _, i => i
  | ℓ :: L, s, i =>
    if i < s + ℓ then (if i = s then s + ℓ - 1 else i - 1) else blkInvAux L (s + ℓ) i

/-- The first point of the block `j`. -/
def blkStartAux : List ℕ → ℕ → ℕ → ℕ
  | [], s, _ => s
  | _ :: _, s, 0 => s
  | ℓ :: L, s, j + 1 => blkStartAux L (s + ℓ) j

/-- The cycle lengths of the cycle type with index `k` of [GM, Table 1], fixed points
included. -/
def repL (k : ℕ) : List ℕ :=
  (table1.getD k ([], 0)).1 ++ List.replicate (23 - (table1.getD k ([], 0)).1.sum) 1

def blkIdx (k i : ℕ) : ℕ := (blkAux (repL k) 0 0 i).1

def blkStart (k j : ℕ) : ℕ := blkStartAux (repL k) 0 j

/-- The codes of the representative with index `k` and of its inverse: its cycles are blocks of
consecutive points, of the lengths `repL k`. -/
def repPair (k : ℕ) : Pair :=
  (horner (fun i => (blkAux (repL k) 0 0 i).2) 23 0, horner (fun i => blkInvAux (repL k) 0 i) 23 0)

def repPairs : List Pair := (List.range 12).map repPair

theorem repPairs_ok : repPairs.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

/-- The representative of the cycle type with index `k`. -/
def blockRep (k : ℕ) : P23 := permAt repPairs repPairs_ok k

theorem repPairs_getD {k : ℕ} (hk : k < 12) : repPairs.getD k idPair = repPair k :=
  getD_map_range' _ hk _

theorem blockRep_apply {k : ℕ} (hk : k < 12) (i : Fin 23) :
    (blockRep k i : ℕ) = ap (repPair k).1 i := by
  rw [← repPairs_getD hk]
  rfl

/-- The numbers of monomials of degree `0, …, 12` fixed by an element of each cycle type. -/
def fixTab : List (List ℕ) :=
  [[1, 23, 276, 2300, 14950, 80730, 376740, 1560780, 5852925, 20160075, 64512240, 193536720,
      548354040],
   [1, 7, 36, 140, 470, 1386, 3732, 9276, 21645, 47755, 100528, 202896, 394808],
   [1, 5, 15, 41, 100, 216, 441, 855, 1566, 2766, 4731, 7821, 12606],
   [1, 3, 8, 16, 34, 62, 112, 184, 305, 475, 736, 1088, 1608],
   [1, 3, 6, 10, 15, 25, 40, 60, 85, 115, 160, 220, 295],
   [1, 1, 3, 5, 8, 12, 21, 27, 42, 58, 79, 105, 146],
   [1, 2, 3, 4, 5, 6, 7, 11, 15, 19, 23, 27, 31],
   [1, 1, 2, 2, 4, 4, 6, 6, 11, 11, 16, 16, 24],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3],
   [1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1],
   [1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem blk_preserved :
    (List.range 12).all (fun k => (List.range 23).all fun i =>
      Nat.beq (blkIdx k (ap (repPair k).1 i)) (blkIdx k i)) = true := by decide +kernel

theorem blk_step :
    (List.range 12).all (fun k => (List.range 22).all fun i =>
      !Nat.beq (blkIdx k (i + 1)) (blkIdx k i) || Nat.beq (ap (repPair k).1 i) (i + 1)) = true := by
  decide +kernel

theorem blk_mono :
    (List.range 12).all (fun k => (List.range 22).all fun i =>
      Nat.ble (blkIdx k i) (blkIdx k (i + 1))) = true := by decide +kernel

theorem blk_lt :
    (List.range 12).all (fun k => (List.range 23).all fun i =>
      Nat.blt (blkIdx k i) (repL k).length) = true := by decide +kernel

theorem blk_start :
    (List.range 12).all (fun k => (List.range (repL k).length).all fun j =>
      Nat.blt (blkStart k j) 23 && Nat.beq (blkIdx k (blkStart k j)) j) = true := by
  decide +kernel

theorem blk_sizes :
    (List.range 12).all (fun k => (List.range (repL k).length).all fun j =>
      Nat.beq ((List.range 23).countP fun i => Nat.beq (blkIdx k i) j) ((repL k).getD j 0)) =
      true := by
  decide +kernel

theorem blk_pos : (List.range 12).all (fun k => (repL k).all fun ℓ => Nat.ble 1 ℓ) = true := by
  decide +kernel

theorem blk_profile :
    (List.range 12).all (fun k =>
      eqList (profile (digs (repPair k).1)) (profOf (table1.getD k ([], 0)).1)) = true := by
  decide +kernel

theorem blk_dp : (List.range 12).all (fun k => eqList (dp 12 (repL k)) (fixTab.getD k [])) = true := by
  decide +kernel

theorem cycleType_blockRep {k : ℕ} (hk : k < 12) :
    (blockRep k).cycleType = ((table1.getD k ([], 0)).1 : Multiset ℕ) := by
  have hv : ∀ n ∈ (table1.getD k ([], 0)).1, 2 ≤ n ∧ n ≤ 23 := by
    have hmem : table1.getD k ([], 0) ∈ table1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [table1_length]; exact hk)]
      exact List.getElem_mem _
    exact table1_valid _ hmem
  rw [cycleType_eq_iff (blockRep k) hv, ← digs_code, blockRep, code_permAt, repPairs_getD hk]
  exact eqList_iff.mp (all_range blk_profile hk)

/-- **Fixed monomials of the representatives.** -/
theorem fixCnt_blockRep {k : ℕ} (hk : k < 12) {d : ℕ} (hd : d ≤ 12) :
    fixCnt d (blockRep k) = (fixTab.getD k []).getD d 0 := by
  have hlt := all_range blk_lt hk
  have hst := all_range blk_start hk
  have hsz := all_range blk_sizes hk
  let b : Fin 23 → Fin (repL k).length := fun i =>
    ⟨blkIdx k i, nat_blt_iff.mp (List.all_eq_true.mp hlt i (List.mem_range.mpr i.isLt))⟩
  let r : Fin (repL k).length → Fin 23 := fun j =>
    ⟨blkStart k j, by
      have := List.all_eq_true.mp hst j (List.mem_range.mpr j.isLt)
      simp only [Bool.and_eq_true, nat_blt_iff, nat_beq_iff] at this
      exact this.1⟩
  have hb : ∀ i, b (blockRep k i) = b i := by
    intro i
    apply Fin.ext
    show blkIdx k (blockRep k i : ℕ) = blkIdx k i
    rw [blockRep_apply hk]
    exact nat_beq_iff.mp (List.all_eq_true.mp (all_range blk_preserved hk) i
      (List.mem_range.mpr i.isLt))
  have hmono : Monotone b := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    show blkIdx k i ≤ blkIdx k (i + 1)
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp (all_range blk_mono hk) i
      (List.mem_range.mpr i.isLt))
  have hstep : ∀ i : Fin 23, ∀ h : i.val + 1 < 23, b ⟨i.val + 1, h⟩ = b i →
      blockRep k i = ⟨i.val + 1, h⟩ := by
    intro i h hbi
    have hbi' : blkIdx k (i + 1) = blkIdx k i := congrArg Fin.val hbi
    have := List.all_eq_true.mp (all_range blk_step hk) i (List.mem_range.mpr (by omega))
    rw [hbi', Nat.beq_refl] at this
    apply Fin.ext
    rw [blockRep_apply hk]
    simpa using this
  have hr : ∀ j, b (r j) = j := by
    intro j
    apply Fin.ext
    have := List.all_eq_true.mp hst j (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, nat_blt_iff, nat_beq_iff] at this
    exact this.2
  have hw : (fun j => (univ.filter fun i => b i = j).card) = wL (repL k) := by
    funext j
    have := nat_beq_iff.mp (List.all_eq_true.mp hsz j (List.mem_range.mpr j.isLt))
    rw [countP_range, List.getD_eq_getElem _ _ j.isLt] at this
    rw [wL, Fin.getElem_fin, ← this]
    congr 1
  rw [fixCnt_blocks b r hb hmono hstep hr d, hw,
    ← dp_spec 12 (repL k) (fun ℓ hℓ => Nat.le_of_ble_eq_true
      (List.all_eq_true.mp (all_range blk_pos hk) ℓ hℓ)) d hd,
    eqList_iff.mp (all_range blk_dp hk)]

/-- **Fixed monomials of an element of `M₂₃`**: their number is the entry of `fixTab` for its
cycle type. -/
theorem fixCnt_of_mem {σ : P23} (hσ : σ ∈ M23) {d : ℕ} (hd : d ≤ 12) :
    bkt σ < 12 ∧ fixCnt d σ = (fixTab.getD (bkt σ) []).getD d 0 := by
  obtain ⟨p, hp, ht⟩ := cycleType_mem_table1 hσ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk12 : k < 12 := hk
  have hb : bkt σ = k := (bkt_eq_iff hσ hk).mpr ht
  refine ⟨hb ▸ hk12, ?_⟩
  rw [hb, ← fixCnt_blockRep hk12 hd]
  apply fixCnt_eq_of_cycleType
  rw [ht, cycleType_blockRep hk12, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

open Classical in
/-- The sum over `M₂₃` of the numbers of fixed monomials of degree `d`, from [GM, Table 1]. -/
theorem sum_fixCnt {d : ℕ} (hd : d ≤ 12) :
    ∑ σ ∈ univ.filter (· ∈ M23), fixCnt d σ =
      ∑ k ∈ range 12, buckets.getD k 0 * (fixTab.getD k []).getD d 0 := by
  rw [Finset.sum_congr rfl fun σ hσ => (fixCnt_of_mem (mem_filter.mp hσ).2 hd).2,
    ← Finset.sum_fiberwise_of_maps_to (t := range 12) (g := bkt)
      (fun σ hσ => mem_range.mpr (fixCnt_of_mem (mem_filter.mp hσ).2 hd).1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (fixTab.getD k []).getD d 0)
      (fun σ hσ => by rw [(mem_filter.mp hσ).2]),
    sum_const, smul_eq_mul, card_bkt (by have := mem_range.mp hk; omega)]

/-- The dimensions of [GM, Table 7]. -/
def molienTab : List ℕ := [1, 1, 2, 3, 5, 8, 14, 23, 40, 67, 116, 202, 361]

theorem molien_sums :
    (List.range 13).all (fun d =>
      Nat.beq (∑ k ∈ range 12, buckets.getD k 0 * (fixTab.getD k []).getD d 0)
        (10200960 * molienTab.getD d 0)) = true := by
  decide +kernel

/-! ### Burnside's lemma -/

/-- `σ` sends the exponent vector `m` to `m ∘ σ⁻¹`, as `rename σ` does with monomials. -/
instance (d : ℕ) : MulAction P23 (mons d) where
  smul σ m := ⟨m.1 ∘ ⇑σ⁻¹, mem_mons.mpr ((Equiv.sum_comp σ⁻¹ m.1).trans (mem_mons.mp m.2))⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_val {d : ℕ} (σ : P23) (m : mons d) : (σ • m).1 = m.1 ∘ ⇑σ⁻¹ := rfl

theorem natCard_fixedBy (d : ℕ) (g : M23) :
    Nat.card (MulAction.fixedBy (mons d) g) = fixCnt d g := by
  rw [fixCnt, ← Nat.card_eq_finsetCard]
  have hfix : ∀ x : mons d, x ∈ MulAction.fixedBy (mons d) g ↔
      ∀ i, x.1 ((g : P23) i) = x.1 i := by
    intro x
    rw [MulAction.mem_fixedBy]
    constructor
    · intro hx i
      have := congrArg (fun y : mons d => y.1 ((g : P23) i)) hx
      simp only [Subgroup.smul_def, smul_val, Function.comp_apply, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply] at this
      exact this.symm
    · intro hx
      apply Subtype.ext
      funext j
      rw [Subgroup.smul_def, smul_val, Function.comp_apply]
      have := hx ((g : P23)⁻¹ j)
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      simpa using this.symm
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, mem_filter.mpr ⟨x.1.2, (hfix x.1).mp x.2⟩⟩
      invFun := fun m => ⟨⟨m.1, (mem_filter.mp m.2).1⟩, (hfix _).mpr (mem_filter.mp m.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
/-- **Burnside's lemma** for the monomials of degree `d`. -/
theorem card_orbits_mul (d : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient M23 (mons d)) * 10200960 =
      ∑ σ ∈ univ.filter (· ∈ M23), fixCnt d σ := by
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group M23 (mons d)
  simp only [Fintype.card_eq_nat_card, natCard_fixedBy, card_M23] at h
  rw [← h, Finset.sum_subtype (univ.filter (· ∈ M23)) (p := (· ∈ M23)) (by simp)]

/-- The numbers of orbits of `M₂₃` on the monomials of degree `0, …, 12`. -/
theorem natCard_orbits {d : ℕ} (hd : d ≤ 12) :
    Nat.card (MulAction.orbitRel.Quotient M23 (mons d)) = molienTab.getD d 0 := by
  have h1 := card_orbits_mul d
  rw [sum_fixCnt hd, nat_beq_iff.mp (all_range molien_sums (Nat.lt_succ_of_le hd))] at h1
  omega

/-! ### Invariants and orbit sums -/

open MvPolynomial

/-- The homogeneous `M₂₃`-invariant polynomials of degree `d`. -/
def invariants (d : ℕ) : Submodule ℚ (MvPolynomial (Fin 23) ℚ) where
  carrier := {p | p ∈ homogeneousSubmodule (Fin 23) ℚ d ∧ ∀ σ ∈ M23, rename σ p = p}
  add_mem' := fun {p q} hp hq =>
    ⟨Submodule.add_mem _ hp.1 hq.1, fun σ hσ => by rw [map_add, hp.2 σ hσ, hq.2 σ hσ]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun σ _ => map_zero _⟩
  smul_mem' := fun c p hp =>
    ⟨Submodule.smul_mem _ c hp.1, fun σ hσ => by rw [map_smul, hp.2 σ hσ]⟩

/-- The exponent vector `m` as a monomial. -/
noncomputable def toFS (m : Fin 23 → ℕ) : Fin 23 →₀ ℕ := Finsupp.equivFunOnFinite.symm m

theorem toFS_injective : Function.Injective toFS := Finsupp.equivFunOnFinite.symm.injective

theorem toFS_smul {d : ℕ} (σ : P23) (m : mons d) :
    toFS (σ • m).1 = Finsupp.mapDomain σ (toFS m.1) := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

theorem degree_toFS {d : ℕ} (m : mons d) : (toFS m.1).degree = d :=
  (Finsupp.degree_eq_sum _).trans (mem_mons.mp m.2)

theorem coeff_smul_of_mem {d : ℕ} {p : MvPolynomial (Fin 23) ℚ} (hp : p ∈ invariants d)
    {σ : P23} (hσ : σ ∈ M23) (m : mons d) :
    p.coeff (toFS (σ • m).1) = p.coeff (toFS m.1) := by
  rw [toFS_smul]
  calc p.coeff (Finsupp.mapDomain σ (toFS m.1))
      = (rename σ p).coeff (Finsupp.mapDomain σ (toFS m.1)) := by rw [hp.2 σ hσ]
    _ = p.coeff (toFS m.1) := coeff_rename_mapDomain _ σ.injective _ _

/-- The coefficients of an invariant at representatives of the orbits. -/
noncomputable def coeffOrb (d : ℕ) :
    invariants d →ₗ[ℚ] (MulAction.orbitRel.Quotient M23 (mons d) → ℚ) where
  toFun p q := p.1.coeff (toFS q.out.1)
  map_add' p q := by
    funext x
    simp
  map_smul' c p := by
    funext x
    simp

theorem coeff_out {d : ℕ} {p : MvPolynomial (Fin 23) ℚ} (hp : p ∈ invariants d) (m : mons d) :
    p.coeff (toFS (⟦m⟧ : MulAction.orbitRel.Quotient M23 (mons d)).out.1) = p.coeff (toFS m.1) := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel M23 (mons d)) m)
  rw [← hg]
  exact coeff_smul_of_mem hp g.2 m

theorem coeffOrb_injective (d : ℕ) : Function.Injective (coeffOrb d) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  apply Subtype.ext
  ext n
  rw [Submodule.coe_zero]
  show p.1.coeff n = 0
  by_cases hn : n.degree = d
  · let m : mons d := ⟨n, mem_mons.mpr ((Finsupp.degree_eq_sum n).symm.trans hn)⟩
    have h0 := congrFun (LinearMap.mem_ker.mp hp) ⟦m⟧
    have h1 : toFS m.1 = n := Finsupp.equivFunOnFinite.symm_apply_apply n
    rw [← h1, ← coeff_out p.2 m]
    exact h0
  · exact ((mem_homogeneousSubmodule d p.1).mp p.2.1).coeff_eq_zero hn

/-- The sum of the monomials, weighted by a function of their orbits. -/
noncomputable def orbSum (d : ℕ) (f : MulAction.orbitRel.Quotient M23 (mons d) → ℚ) :
    MvPolynomial (Fin 23) ℚ :=
  ∑ m : mons d, f ⟦m⟧ • monomial (toFS m.1) 1

theorem orbSum_mem (d : ℕ) (f : MulAction.orbitRel.Quotient M23 (mons d) → ℚ) :
    orbSum d f ∈ invariants d := by
  refine ⟨Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
    ((mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial _ (degree_toFS m))),
    fun σ hσ => ?_⟩
  unfold orbSum
  rw [map_sum]
  simp only [map_smul, rename_monomial, ← toFS_smul]
  let g : M23 := ⟨σ, hσ⟩
  have hq : ∀ m : mons d, (⟦g • m⟧ : MulAction.orbitRel.Quotient M23 (mons d)) = ⟦m⟧ :=
    fun m => Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit _ _))
  calc ∑ m : mons d, f ⟦m⟧ • monomial (toFS (σ • m).1) (1 : ℚ)
      = ∑ m : mons d, f ⟦g • m⟧ • monomial (toFS (g • m).1) (1 : ℚ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hq m]
        rfl
    _ = ∑ m : mons d, f ⟦m⟧ • monomial (toFS m.1) (1 : ℚ) :=
        Equiv.sum_comp (MulAction.toPerm g) (fun m => f ⟦m⟧ • monomial (toFS m.1) (1 : ℚ))

theorem coeffOrb_orbSum (d : ℕ) (f : MulAction.orbitRel.Quotient M23 (mons d) → ℚ) :
    coeffOrb d ⟨orbSum d f, orbSum_mem d f⟩ = f := by
  funext q
  show (orbSum d f).coeff (toFS q.out.1) = f q
  classical
  unfold orbSum
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    toFS_injective.eq_iff, ← Subtype.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg f (Quotient.out_eq q)

/-- **The dimension of the invariants of degree `d` is the number of orbits on monomials.** -/
theorem finrank_invariants (d : ℕ) :
    Module.finrank ℚ (invariants d) = Nat.card (MulAction.orbitRel.Quotient M23 (mons d)) := by
  classical
  have hsurj : Function.Surjective (coeffOrb d) :=
    fun f => ⟨⟨orbSum d f, orbSum_mem d f⟩, coeffOrb_orbSum d f⟩
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective (coeffOrb d) ⟨coeffOrb_injective d, hsurj⟩),
    Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card]

/-- **[GM, Proposition 8.1 (iii), Table 7].**  The dimensions of the spaces of homogeneous
`M₂₃`-invariant polynomials of degree `0, …, 12`: `1, 1, 2, 3, 5, 8, 14, 23, 40, 67, 116, 202,
361`. -/
theorem finrank_invariants_table {d : ℕ} (hd : d ≤ 12) :
    Module.finrank ℚ (invariants d) = molienTab.getD d 0 := by
  rw [finrank_invariants, natCard_orbits hd]

end Mathieu
