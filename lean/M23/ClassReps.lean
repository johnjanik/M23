/-
Representatives of conjugacy classes of `M₂₃` and the classes 3A, 4A, 5A, 6A, 8A.

`M23.Data.classRepL` lists nine elements of `M₂₃`, with the cycle types of the classes
3A, 4A, 5A, 6A, 8A, 7A, 11A, 14A, 15A (`rep`, `rep_mem`, `cycleType_rep`; checked by the
kernel).

* `card_centralizer_rep`: the number of elements of `M₂₃` that commute with `rep k`
  (the compiled count `cen_eq`).
* `conj_rep_of_cycleType`: for the first five, every element of `M₂₃` with the cycle type
  of `rep k` is conjugate to `rep k` in `M₂₃`.  The class of `rep k` has
  `|M₂₃| / |C(rep k)|` elements, which is the number of elements of that cycle type
  ([GM, Table 1], the compiled census).

So `conj_rep_of_cycleType` depends on the two compiled counts `census_eq` and `cen_eq`.
-/
import M23.ClassCount
import M23.Census

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-! ### The representatives -/

theorem classRepL_ok : classRepL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

theorem classRepL_mem :
    (List.range 9).all (fun k => sift chain (classRepL.getD k idPair).1) = true := by
  decide +kernel

/-- The representative with index `k`; the indices `0, …, 8` are the classes 3A, 4A, 5A,
6A, 8A, 7A, 11A, 14A, 15A. -/
def rep (k : ℕ) : P23 := permAt classRepL classRepL_ok k

theorem code_rep (k : ℕ) : code (rep k) = (classRepL.getD k idPair).1 := code_permAt _ _ k

theorem rep_mem {k : ℕ} (hk : k < 9) : rep k ∈ M23 := by
  rw [mem_M23_iff, code_rep]
  exact all_range classRepL_mem hk

/-- The cycle types of the representatives. -/
def repTypes : List (List ℕ) :=
  [[3, 3, 3, 3, 3, 3], [4, 4, 4, 4, 2, 2], [5, 5, 5, 5], [6, 6, 3, 3, 2, 2], [8, 8, 4, 2],
    [7, 7, 7], [11, 11], [14, 7, 2], [15, 5, 3]]

theorem repTypes_valid : ∀ k < 9, ∀ n ∈ repTypes.getD k [], 2 ≤ n ∧ n ≤ 23 := by decide

theorem rep_profile :
    (List.range 9).all (fun k =>
      eqList (profile (digs (classRepL.getD k idPair).1)) (profOf (repTypes.getD k []))) =
      true := by
  decide +kernel

theorem cycleType_rep {k : ℕ} (hk : k < 9) :
    (rep k).cycleType = (repTypes.getD k [] : Multiset ℕ) := by
  rw [cycleType_eq_iff (rep k) (repTypes_valid k hk), ← digs_code, code_rep]
  exact eqList_iff.mp (all_range rep_profile hk)

/-! ### Centralizers -/

theorem getD_map_range {α : Type*} (f : ℕ → α) {n k : ℕ} (hk : k < n) (d : α) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem cenL_getD {j : ℕ} (hj : j < 11) : cenL.getD j #[] = digs (cenCode j) :=
  getD_map_range _ hj _

theorem cenL_length : cenL.length = 11 := by simp [cenL]

theorem cen_digits :
    (List.range 11).all (fun k =>
      Nat.beq (pack cenCounts / (2 ^ 32) ^ k % 2 ^ 32) (cenCounts.getD k 0)) = true := by
  decide +kernel

open Classical in
/-- The total of the flags over the elements of `M₂₃`. -/
theorem cen_sum :
    ∑ σ ∈ Finset.univ.filter (· ∈ M23), ∑ j ∈ Finset.range 11,
      cond (commutes (arr σ) (cenL.getD j #[])) 1 0 * (2 ^ 32) ^ j = pack cenCounts := by
  rw [← cen_eq, cenCensus, range_eq_arr, sumProds_chain _ chain valid_gens' chain_wf 1]
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · ext σ
    simp [prodSet_chain]
  · rw [one_mul, flagSum_eq, cenL_length]

open Classical in
/-- The number of elements of `M₂₃` that commute with the `j`-th permutation. -/
theorem card_commutes {j : ℕ} (hj : j < 11) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ : P23 =>
      commutes (arr σ) (cenL.getD j #[]) = true).card = cenCounts.getD j 0 := by
  rw [card_flag _ (fun j (σ : P23) => commutes (arr σ) (cenL.getD j #[])) 11
    (by rw [card_M23_filter]; norm_num) hj, cen_sum]
  exact nat_beq_iff.mp (all_range cen_digits hj)

open Classical in
/-- **The order of the centralizer of `rep k` in `M₂₃`** (compiled count). -/
theorem card_centralizer_rep {k : ℕ} (hk : k < 9) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ : P23 => σ * rep k = rep k * σ).card =
      cenCounts.getD (k + 2) 0 := by
  have e : cenL.getD (k + 2) #[] = arr (rep k) := by
    rw [cenL_getD (by omega), ← digs_code, code_rep]
    simp [cenCode]
  refine Eq.trans ?_ (card_commutes (j := k + 2) (by omega))
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  rw [e, commutes_arr]

/-! ### The classes of the first five representatives -/

/-- The number of elements of `M₂₃` with the cycle types of 3A, 4A, 5A, 6A, 8A
([GM, Table 1]). -/
def repCounts : List ℕ := [56672, 318780, 680064, 850080, 1275120]

theorem repCounts_check :
    ∀ k < 5, (repTypes.getD k [], repCounts.getD k 0) ∈ table1 ∧
      cenCounts.getD (k + 2) 0 * repCounts.getD k 0 = 10200960 := by
  decide

/-- **The classes 3A, 4A, 5A, 6A, 8A are determined by the cycle type**: an element of
`M₂₃` with the cycle type of `rep k`, `k < 5`, is conjugate to `rep k` in `M₂₃`. -/
theorem conj_rep_of_cycleType {k : ℕ} (hk : k < 5) {a : P23} (ha : a ∈ M23)
    (ht : a.cycleType = (repTypes.getD k [] : Multiset ℕ)) :
    ∃ h ∈ M23, h * rep k * h⁻¹ = a := by
  classical
  obtain ⟨htab, hmul⟩ := repCounts_check k hk
  have hk9 : k < 9 := by omega
  set x := rep k with hx
  -- the class of `x` and the set of the elements of its cycle type
  let O : Set P23 := {a | ∃ h ∈ M23, h * x * h⁻¹ = a}
  let K : Set P23 := {a | a ∈ M23 ∧ a.cycleType = (repTypes.getD k [] : Multiset ℕ)}
  have hOK : O ⊆ K := by
    rintro a ⟨h, hh, rfl⟩
    refine ⟨M23.mul_mem (M23.mul_mem hh (rep_mem hk9)) (M23.inv_mem hh), ?_⟩
    rw [Equiv.Perm.cycleType_conj, hx, cycleType_rep hk9]
  have hK : K.ncard = repCounts.getD k 0 :=
    (Nat.card_coe_set_eq K).symm.trans (card_cycleType htab)
  -- the fibers of `h ↦ h x h⁻¹` are cosets of the centralizer
  have hcen : {z : P23 | z ∈ M23 ∧ z * x = x * z}.ncard = cenCounts.getD (k + 2) 0 := by
    rw [← card_centralizer_rep hk9, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [hx]
  have hfib : ∀ a ∈ O, {h : P23 | h ∈ (M23 : Set P23) ∧ h * x * h⁻¹ = a}.ncard =
      cenCounts.getD (k + 2) 0 := by
    rintro a ⟨h₀, hh₀, rfl⟩
    have e : {h : P23 | h ∈ (M23 : Set P23) ∧ h * x * h⁻¹ = h₀ * x * h₀⁻¹} =
        (fun z => h₀ * z) '' {z : P23 | z ∈ M23 ∧ z * x = x * z} := by
      ext h
      constructor
      · rintro ⟨hh, e⟩
        refine ⟨h₀⁻¹ * h, ⟨M23.mul_mem (M23.inv_mem hh₀) hh, ?_⟩, by group⟩
        calc h₀⁻¹ * h * x = h₀⁻¹ * (h * x * h⁻¹) * h := by group
          _ = h₀⁻¹ * (h₀ * x * h₀⁻¹) * h := by rw [e]
          _ = x * (h₀⁻¹ * h) := by group
      · rintro ⟨z, ⟨hz, e⟩, rfl⟩
        refine ⟨M23.mul_mem hh₀ hz, ?_⟩
        calc h₀ * z * x * (h₀ * z)⁻¹ = h₀ * (z * x) * z⁻¹ * h₀⁻¹ := by group
          _ = h₀ * (x * z) * z⁻¹ * h₀⁻¹ := by rw [e]
          _ = h₀ * x * h₀⁻¹ := by group
    rw [e, Set.ncard_image_of_injective _ (mul_right_injective h₀), hcen]
  have hM : (M23 : Set P23).ncard = 10200960 := by
    rw [← card_M23_filter, ← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp
  have hmulO := ncard_eq_mul_of_fibers (fun h : P23 => h * x * h⁻¹) (M23 : Set P23) O
    (fun h hh => ⟨h, hh, rfl⟩) _ hfib
  rw [hM] at hmulO
  have hO : O.ncard = repCounts.getD k 0 := by
    have hpos : 0 < cenCounts.getD (k + 2) 0 := by
      rcases Nat.eq_zero_or_pos (cenCounts.getD (k + 2) 0) with h0 | h0
      · rw [h0, zero_mul] at hmul
        omega
      · exact h0
    exact Nat.eq_of_mul_eq_mul_left hpos (hmulO.symm.trans hmul.symm)
  have hEq : O = K := Set.eq_of_subset_of_ncard_le hOK (by rw [hK, hO]) (Set.toFinite K)
  have : a ∈ K := ⟨ha, ht⟩
  rw [← hEq] at this
  exact this

end Mathieu
