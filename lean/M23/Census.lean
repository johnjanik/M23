/-
The census of the elements of `M₂₃` [GM, Table 1 and Proposition 6.1].

All `10 200 960` elements of `M₂₃` are visited once, as products of table entries of the
stabilizer chain.  For each element the cycle type is computed, and the number of duads
and the number of heptads that it maps to themselves.  The results:

* the number of elements of each of the twelve cycle types (`card_cycleType`), and the
  fact that no other cycle type occurs (`cycleType_mem_table1`);
* every element fixes as many duads as heptads (`card_fixed_duads_eq_card_fixed_heptads`):
  the two permutation characters of degree `253` are equal.

**Trust.**  The count itself is the theorem `census_eq` of `M23.CensusCount`, which is
proved by `native_decide`, that is, by running the compiled functions of
`M23Native.Census`.  The theorems of this file depend on it.  Everything else, including
the proof that those functions compute what is claimed, is checked by the kernel.
-/
import M23.CensusCount
import M23.Centralizer

namespace Mathieu

open M23.Kit M23.Data M23.Native Equiv.Perm

/-! ### The lengths of the cycles through the points -/

section per

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The length of the cycle of `σ` through `x`. -/
def per (σ : Equiv.Perm α) (x : α) : ℕ :=
  if σ x = x then 1 else (σ.cycleOf x).support.card

theorem per_of_ne {σ : Equiv.Perm α} {x : α} (hx : σ x ≠ x) :
    per σ x = (σ.cycleOf x).support.card := by
  simp [per, hx]

theorem per_eq_one_iff {σ : Equiv.Perm α} {x : α} : per σ x = 1 ↔ σ x = x := by
  unfold per
  split_ifs with h
  · simp [h]
  · have := two_le_card_support_cycleOf_iff.mpr h
    constructor
    · intro h1
      omega
    · intro h1
      exact absurd h1 h

theorem per_pos (σ : Equiv.Perm α) (x : α) : 0 < per σ x := by
  unfold per
  split_ifs with h
  · exact Nat.one_pos
  · have := two_le_card_support_cycleOf_iff.mpr h
    omega

theorem per_le (σ : Equiv.Perm α) (x : α) : per σ x ≤ Fintype.card α := by
  unfold per
  split_ifs with h
  · exact Fintype.card_pos_iff.mpr ⟨x⟩
  · exact Finset.card_le_univ _

/-- A power of `σ` fixes a point that `σ` moves exactly when the exponent is a multiple of
the length of its cycle. -/
theorem pow_apply_eq_iff {σ : Equiv.Perm α} {x : α} (hx : σ x ≠ x) (k : ℕ) :
    (σ ^ k) x = x ↔ (σ.cycleOf x).support.card ∣ k := by
  have hc := isCycle_cycleOf σ hx
  have hcx : σ.cycleOf x x ≠ x := by
    rw [cycleOf_apply_self]
    exact hx
  rw [← cycleOf_pow_apply_self, ← hc.pow_eq_one_iff' hcx, ← hc.orderOf,
    orderOf_dvd_iff_pow_eq_one]

theorem pow_per_apply (σ : Equiv.Perm α) (x : α) : (σ ^ per σ x) x = x := by
  unfold per
  split_ifs with h
  · rw [pow_one, h]
  · exact (pow_apply_eq_iff h _).mpr dvd_rfl

theorem pow_apply_ne (σ : Equiv.Perm α) (x : α) {k : ℕ} (h0 : 0 < k) (hk : k < per σ x) :
    (σ ^ k) x ≠ x := by
  unfold per at hk
  split_ifs at hk with h
  · omega
  · intro e
    have := Nat.le_of_dvd h0 ((pow_apply_eq_iff h k).mp e)
    omega

/-- The points on cycles of length `j` are `j` times the number of such cycles. -/
theorem card_per (σ : Equiv.Perm α) {j : ℕ} (hj : 2 ≤ j) :
    (Finset.univ.filter fun x => per σ x = j).card = j * σ.cycleType.count j := by
  have hcount : σ.cycleType.count j =
      (σ.cycleFactorsFinset.filter fun c => j = c.support.card).card := by
    rw [cycleType_def, Multiset.count_map]
    rfl
  have hset : (Finset.univ.filter fun x => per σ x = j) =
      (σ.cycleFactorsFinset.filter fun c => j = c.support.card).biUnion support := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h
      have hx : σ x ≠ x := fun h' => by
        rw [per_eq_one_iff.mpr h'] at h
        omega
      refine ⟨σ.cycleOf x,
        ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx), ?_⟩, ?_⟩
      · rw [← h, per_of_ne hx]
      · rw [mem_support_cycleOf_iff]
        exact ⟨SameCycle.refl _ _, mem_support.mpr hx⟩
    · rintro ⟨c, ⟨hc, hj'⟩, hxc⟩
      have hx : σ x ≠ x := mem_support.mp (mem_cycleFactorsFinset_support_le hc hxc)
      rw [per_of_ne hx, ← cycle_is_cycleOf hxc hc, hj']
  rw [hset, Finset.card_biUnion, hcount]
  · rw [Finset.sum_congr rfl fun c hc => ((Finset.mem_filter.mp hc).2).symm, Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro c hc d hd hne
    exact (cycleFactorsFinset_pairwise_disjoint σ (Finset.mem_filter.mp hc).1
      (Finset.mem_filter.mp hd).1 hne).disjoint_support

/-- The number of fixed points. -/
theorem card_per_one (σ : Equiv.Perm α) :
    (Finset.univ.filter fun x => per σ x = 1).card = Fintype.card α - σ.cycleType.sum := by
  rw [sum_cycleType]
  have h1 : (Finset.univ.filter fun x => per σ x = 1) = Finset.univ.filter fun x => σ x = x := by
    ext x
    simp [per_eq_one_iff]
  have h2 : σ.support = Finset.univ.filter fun x => ¬σ x = x := by
    ext x
    simp
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x => σ x = x)
  rw [h1, h2]
  rw [Finset.card_univ] at h3
  omega

end per

/-! ### What the compiled functions compute: the cycle type -/

theorem periodAux_spec {a : Array ℕ} {σ : P23} (ha : ∀ i : Fin 23, a.getD i 0 = σ i)
    (i : Fin 23) :
    ∀ (j fuel : ℕ) (p : Fin 23) (k : ℕ), (σ ^ j) p = i → (∀ j' < j, (σ ^ j') p ≠ i) →
      j < fuel → periodAux a i fuel p k = k + j
  | j, 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero j)
  | 0, fuel + 1, p, k, h, _, _ => by
    have hp : p = i := by simpa using h
    subst hp
    rw [periodAux, nat_beq_iff.mpr rfl]
    rfl
  | j + 1, fuel + 1, p, k, h, hmin, hf => by
    have hp : p ≠ i := by simpa using hmin 0 (Nat.succ_pos j)
    have hne : Nat.beq (p : ℕ) (i : ℕ) = false := by
      cases hb : Nat.beq (p : ℕ) (i : ℕ)
      · rfl
      · exact absurd (Fin.ext (nat_beq_iff.mp hb)) hp
    rw [periodAux, hne, Bool.cond_false, ha p,
      periodAux_spec ha i j fuel (σ p) (k + 1) ?_ ?_ (by omega)]
    · omega
    · rw [← h, pow_succ, Equiv.Perm.mul_apply]
    · intro j' hj' e
      exact hmin (j' + 1) (by omega) (by rw [pow_succ, Equiv.Perm.mul_apply]; exact e)

theorem period_arr (σ : P23) (i : Fin 23) : period (arr σ) i = per σ i := by
  have hpos := per_pos σ i
  have hle := per_le σ i
  rw [Fintype.card_fin] at hle
  unfold period
  rw [arr_getD, periodAux_spec (arr_getD σ) i (per σ i - 1) 23 (σ i) 1 ?_ ?_ (by omega)]
  · omega
  · rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_per_apply]
  · intro j' hj' e
    exact pow_apply_ne σ i (Nat.succ_pos j') (by omega)
      (by rw [pow_succ, Equiv.Perm.mul_apply]; exact e)

theorem countP_range (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = (Finset.univ.filter fun i : Fin n => q i = true).card := by
  have h0 : (List.range n).toFinset = Finset.range n := by
    ext i
    simp
  have h1 : (Finset.univ.filter fun i : Fin n => q i = true).map Fin.valEmbedding =
      (Finset.range n).filter fun i => q i = true := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, hj⟩
    · rintro ⟨hi, hq⟩
      exact ⟨⟨i, hi⟩, hq, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h1, ← h0, ← List.toFinset_filter,
    List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]

/-- The profile of a permutation: the number of points on cycles of each length. -/
theorem profile_arr (σ : P23) :
    profile (arr σ) =
      (List.range 24).map fun j => (Finset.univ.filter fun i : Fin 23 => per σ i = j).card := by
  unfold profile tally
  refine List.map_congr_left fun j _ => ?_
  rw [List.countP_map, countP_range]
  congr 1
  ext i
  simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_iff,
    period_arr]
  exact eq_comm

/-- **The profile determines the cycle type.** -/
theorem cycleType_eq_iff (σ : P23) {t : List ℕ} (ht : ∀ n ∈ t, 2 ≤ n ∧ n ≤ 23) :
    σ.cycleType = (t : Multiset ℕ) ↔ profile (arr σ) = profOf t := by
  rw [profile_arr, profOf, List.map_inj_left]
  constructor
  · intro h j _
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have := per_pos σ i
      omega
    by_cases h1 : j = 1
    · subst h1
      simp only [one_ne_zero, ↓reduceIte]
      rw [card_per_one, h, Fintype.card_fin, Multiset.sum_coe]
    · simp only [h0, h1, ↓reduceIte]
      rw [card_per σ (by omega), h, Multiset.coe_count]
  · intro h
    ext j
    by_cases hj : 2 ≤ j ∧ j < 24
    · have h2 := h j (List.mem_range.mpr hj.2)
      simp only [show ¬j = 0 by omega, show ¬j = 1 by omega, ↓reduceIte] at h2
      rw [card_per σ hj.1] at h2
      rw [Multiset.coe_count]
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    · rw [Multiset.count_eq_zero.mpr, Multiset.count_eq_zero.mpr]
      · intro hm
        have := ht j (by simpa using hm)
        omega
      · intro hm
        have h2 := two_le_of_mem_cycleType hm
        have h3 := le_card_support_of_mem_cycleType hm
        have h4 := Finset.card_le_univ σ.support
        rw [Fintype.card_fin] at h4
        omega

/-! ### What the compiled functions compute: the position in a list -/

theorem eqList_iff : ∀ {l m : List ℕ}, eqList l m = true ↔ l = m
  | [], [] => by simp [eqList]
  | [], _ :: _ => by simp [eqList]
  | _ :: _, [] => by simp [eqList]
  | x :: l, y :: m => by simp [eqList, eqList_iff (l := l) (m := m)]

theorem indexOf_le (l : List ℕ) : ∀ ts : List (List ℕ), indexOf l ts ≤ ts.length
  | [] => le_rfl
  | t :: ts => by
    have := indexOf_le l ts
    unfold indexOf
    cases eqList l t <;> simp [this]

theorem indexOf_eq_iff (l : List ℕ) :
    ∀ ts : List (List ℕ), ts.Nodup → ∀ (k : ℕ) (hk : k < ts.length),
      indexOf l ts = k ↔ ts[k] = l
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | t :: ts, hnd, k, hk => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    unfold indexOf
    cases h : eqList l t
    · have hne : t ≠ l := fun e => by
        rw [eqList_iff.mpr e.symm] at h
        cases h
      cases k with
      | zero => simp [hne]
      | succ k =>
        have := indexOf_eq_iff l ts hnd' k (by simpa using hk)
        simp [this]
    · have he : l = t := eqList_iff.mp h
      subst he
      cases k with
      | zero => simp
      | succ k =>
        simp only [Bool.cond_true, List.getElem_cons_succ]
        constructor
        · intro h0
          omega
        · intro h1
          exact absurd (h1 ▸ List.getElem_mem _) hnot

/-! ### What the compiled functions compute: the sets mapped to themselves -/

theorem stable_iff (σ : P23) (m : ℕ) :
    stable (arr σ) m ((List.range 23).filter (Nat.testBit m)) = true ↔
      (pts m).image σ = pts m := by
  have h1 : stable (arr σ) m ((List.range 23).filter (Nat.testBit m)) = true ↔
      ∀ i : Fin 23, i ∈ pts m → σ i ∈ pts m := by
    simp only [stable, List.all_eq_true, List.mem_filter, List.mem_range, mem_pts]
    constructor
    · intro h i hi
      have := h i ⟨i.isLt, hi⟩
      rwa [arr_getD] at this
    · rintro h p ⟨hp, hm⟩
      have := h ⟨p, hp⟩ hm
      rwa [← arr_getD] at this
  rw [h1]
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
      (by rw [Finset.card_image_of_injective _ σ.injective])
  · intro h i hi
    rw [← h]
    exact Finset.mem_image_of_mem σ hi

theorem fixCount_eq (σ : P23) (l : List ℕ) :
    fixCount (arr σ) (withPts l) = l.countP fun m => decide ((pts m).image σ = pts m) := by
  unfold fixCount withPts
  rw [List.countP_map]
  refine List.countP_congr fun m _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact stable_iff σ m

/-- If the masks of a list cover a family of sets and the list is as long as the family
is large, then the compiled count is the number of sets of the family that the permutation
maps to themselves. -/
theorem ncard_fixed {l : List ℕ} {S : Set (Finset (Fin 23))} (hS : S.ncard = l.length)
    (hcov : ∀ s ∈ S, ∃ m ∈ l, s = pts m) (σ : P23) :
    {s | s ∈ S ∧ s.image σ = s}.ncard = fixCount (arr σ) (withPts l) := by
  classical
  let T : Finset (Finset (Fin 23)) := (l.map pts).toFinset
  have hsub : S ⊆ ↑T := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := hcov s hs
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have hTle : T.card ≤ l.length := by
    simpa using List.toFinset_card_le (l := l.map pts)
  have hST : S = ↑T :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, hS]; exact hTle)
      T.finite_toSet
  have hTcard : T.card = (l.map pts).length := by
    have := Set.ncard_coe_finset T
    rw [← hST, hS] at this
    rw [List.length_map, ← this]
  have hnd : (l.map pts).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    exact hTcard
  have hset : {s | s ∈ S ∧ s.image σ = s} = ↑(T.filter fun s => s.image σ = s) := by
    ext s
    simp [hST]
  have hfil := List.toFinset_filter (l.map pts) (fun s => decide (s.image σ = s))
  simp only [decide_eq_true_eq] at hfil
  rw [hset, Set.ncard_coe_finset, fixCount_eq, ← hfil,
    List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter, List.countP_map]
  rfl

theorem duadList_length : duadList.length = 253 := by decide +kernel

theorem heptadList_length : heptadList.length = 253 := by decide +kernel

theorem exists_mask_of_card_two {s : Finset (Fin 23)} (hs : s.card = 2) :
    ∃ m ∈ duadList, s = pts m := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  have key : ∀ a b : Fin 23, b < a →
      ∃ m ∈ duadList, ({a, b} : Finset (Fin 23)) = pts m := fun a b h =>
    ⟨2 ^ (a : ℕ) ||| 2 ^ (b : ℕ), by
      simp only [duadList, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨a, a.isLt, b, h, rfl⟩, pair_eq a b⟩
  rcases lt_or_gt_of_ne hab with h | h
  · rw [Finset.pair_comm]
    exact key b a h
  · exact key a b h

theorem ncard_duads : {s : Finset (Fin 23) | s.card = 2}.ncard = 253 := by
  have h : {s : Finset (Fin 23) | s.card = 2} =
      ↑(Finset.powersetCard 2 (Finset.univ : Finset (Fin 23))) := by
    ext s
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

/-! ### The census -/

/-- The bucket of a permutation. -/
def bkt (σ : P23) : ℕ := bucket (withPts duadList) (withPts heptadList) targets (arr σ)

theorem targets_length : targets.length = 12 := rfl

theorem table1_length : table1.length = 12 := rfl

theorem targets_nodup : targets.Nodup := by decide +kernel

theorem table1_valid : ∀ p ∈ table1, ∀ n ∈ p.1, 2 ≤ n ∧ n ≤ 23 := by decide

theorem pack_digits :
    (List.range 14).all (fun k =>
      Nat.beq (pack buckets / 2 ^ (32 * k) % 2 ^ 32) (buckets.getD k 0)) = true := by
  decide +kernel

theorem bkt_lt (σ : P23) : bkt σ < 14 := by
  have := indexOf_le (profile (arr σ)) targets
  rw [targets_length] at this
  unfold bkt bucket
  cases Nat.beq (fixCount (arr σ) (withPts duadList)) (fixCount (arr σ) (withPts heptadList))
  · rw [Bool.cond_false, targets_length]
    omega
  · rw [Bool.cond_true]
    omega

theorem weight_eq (A B : List (ℕ × List ℕ)) (T : List (List ℕ)) (a : Array ℕ) :
    weight A B T a = 2 ^ (32 * bucket A B T a) := by
  unfold weight
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]

theorem valid_gens' : ∀ e ∈ gens chain, ∃ σ : P23, IsPairOf σ e := fun e he => by
  obtain ⟨σ, -, hσ⟩ := valid_gens e he
  exact ⟨σ, hσ⟩

theorem prodSet_chain : prodSet chain = (M23 : Set P23) := by
  rw [(chain_main chain valid_gens' chain_wf).1, closure_genSet_chain]

open Classical in
/-- The total weight over the elements of `M₂₃`. -/
theorem census_sum :
    ∑ σ ∈ Finset.univ.filter (· ∈ M23), 2 ^ (32 * bkt σ) = pack buckets := by
  rw [← census_eq, census, range_eq_arr, sumProds_chain _ chain valid_gens' chain_wf 1]
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · ext σ
    simp [prodSet_chain]
  · rw [one_mul, weight_eq]
    rfl

open Classical in
theorem card_M23_filter : (Finset.univ.filter (· ∈ M23)).card = 10200960 := by
  have h : (↑(Finset.univ.filter (· ∈ M23)) : Set P23) = (M23 : Set P23) := by
    ext σ
    simp
  rw [← Set.ncard_coe_finset, h, ← card_M23]
  exact (Nat.card_coe_set_eq _).symm

open Classical in
/-- The number of elements of `M₂₃` in each bucket. -/
theorem card_bkt {k : ℕ} (hk : k < 14) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ => bkt σ = k).card = buckets.getD k 0 := by
  rw [card_bucket _ bkt 14 (fun σ _ => bkt_lt σ) (by rw [card_M23_filter]; norm_num) hk,
    census_sum]
  exact nat_beq_iff.mp (all_range pack_digits hk)

/-- Every element of `M₂₃` maps as many of the listed duads to themselves as of the listed
heptads. -/
theorem fixCount_eq_of_mem {σ : P23} (hσ : σ ∈ M23) :
    fixCount (arr σ) (withPts duadList) = fixCount (arr σ) (withPts heptadList) := by
  classical
  by_contra hne
  have hb : bkt σ = 13 := by
    have hf : Nat.beq (fixCount (arr σ) (withPts duadList))
        (fixCount (arr σ) (withPts heptadList)) = false := by
      cases h : Nat.beq (fixCount (arr σ) (withPts duadList))
        (fixCount (arr σ) (withPts heptadList))
      · rfl
      · exact absurd (nat_beq_iff.mp h) hne
    unfold bkt bucket
    rw [hf, Bool.cond_false, targets_length]
  have h0 := card_bkt (k := 13) (by norm_num)
  rw [show buckets.getD 13 0 = 0 from rfl, Finset.card_eq_zero] at h0
  have hmem : σ ∈ (Finset.univ.filter (· ∈ M23)).filter fun σ => bkt σ = 13 := by
    simp [hσ, hb]
  rw [h0] at hmem
  exact absurd hmem (Finset.notMem_empty σ)

theorem bkt_eq {σ : P23} (hσ : σ ∈ M23) : bkt σ = indexOf (profile (arr σ)) targets := by
  unfold bkt bucket
  rw [nat_beq_iff.mpr (fixCount_eq_of_mem hσ), Bool.cond_true]

theorem targets_getElem {k : ℕ} (hk : k < table1.length) :
    targets[k]'(by rw [targets_length, ← table1_length]; exact hk) = profOf table1[k].1 := by
  simp [targets]

theorem bkt_eq_iff {σ : P23} (hσ : σ ∈ M23) {k : ℕ} (hk : k < table1.length) :
    bkt σ = k ↔ σ.cycleType = (table1[k].1 : Multiset ℕ) := by
  rw [bkt_eq hσ, indexOf_eq_iff _ targets targets_nodup k
      (by rw [targets_length, ← table1_length]; exact hk),
    cycleType_eq_iff σ (table1_valid _ (List.getElem_mem hk)), targets_getElem hk]
  exact eq_comm

theorem natCard_subtype {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **[GM, Table 1].**  The number of elements of `M₂₃` of each cycle type. -/
theorem card_cycleType {t : List ℕ} {n : ℕ} (h : (t, n) ∈ table1) :
    Nat.card {σ : P23 // σ ∈ M23 ∧ σ.cycleType = (t : Multiset ℕ)} = n := by
  classical
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
  have hk12 : k < 12 := hk
  have h1 := card_bkt (k := k) (by omega)
  have h2 : buckets.getD k 0 = n := by
    unfold buckets
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hk),
      List.getElem?_map, List.getElem?_eq_getElem hk, e]
    rfl
  rw [natCard_subtype, ← h2, ← h1]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hσ, ht⟩
    refine ⟨hσ, (bkt_eq_iff hσ hk).mpr ?_⟩
    rw [e]
    exact ht
  · rintro ⟨hσ, hb⟩
    have := (bkt_eq_iff hσ hk).mp hb
    rw [e] at this
    exact ⟨hσ, this⟩

/-- **[GM, Table 1].**  No other cycle type occurs in `M₂₃`. -/
theorem cycleType_mem_table1 {σ : P23} (hσ : σ ∈ M23) :
    ∃ p ∈ table1, σ.cycleType = (p.1 : Multiset ℕ) := by
  classical
  have hlt : bkt σ < 12 := by
    have hle := indexOf_le (profile (arr σ)) targets
    rw [← bkt_eq hσ, targets_length] at hle
    rcases Nat.lt_or_ge (bkt σ) 12 with h | h
    · exact h
    · have hb : bkt σ = 12 := by omega
      have h0 := card_bkt (k := 12) (by norm_num)
      rw [show buckets.getD 12 0 = 0 from rfl, Finset.card_eq_zero] at h0
      have hmem : σ ∈ (Finset.univ.filter (· ∈ M23)).filter fun σ => bkt σ = 12 := by
        simp [hσ, hb]
      rw [h0] at hmem
      exact absurd hmem (Finset.notMem_empty σ)
  have hk : bkt σ < table1.length := hlt
  exact ⟨table1[bkt σ], List.getElem_mem hk, (bkt_eq_iff hσ hk).mp rfl⟩

/-- **[GM, Proposition 6.1].**  Every element of `M₂₃` maps as many duads to themselves as
heptads: the permutation characters of `M₂₃` on the `253` duads and on the `253` heptads are
equal. -/
theorem card_fixed_duads_eq_card_fixed_heptads {σ : P23} (hσ : σ ∈ M23) :
    {s : Finset (Fin 23) | s.card = 2 ∧ s.image σ = s}.ncard =
      {s : Finset (Fin 23) | IsHeptad s ∧ s.image σ = s}.ncard := by
  have h1 := ncard_fixed (S := {s : Finset (Fin 23) | s.card = 2})
    (ncard_duads.trans duadList_length.symm) (fun s hs => exists_mask_of_card_two hs) σ
  have h2 := ncard_fixed (S := {s : Finset (Fin 23) | IsHeptad s})
    (ncard_heptads.trans heptadList_length.symm) (fun s hs => exists_mask_of_isHeptad hs) σ
  exact (h1.trans (fixCount_eq_of_mem hσ)).trans h2.symm

end Mathieu
