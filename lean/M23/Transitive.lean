/-
Transitive subgroups of `M₂₃`.

* `closure_eq_M23_of_pow_23`: `g₂` and an element of order 23 outside `⟨g₂⟩` generate
  `M₂₃`.
* `eq_M23_of_conj_not_mem`: a subgroup of `M₂₃` that contains `g₂` and does not normalize
  `⟨g₂⟩` is `M₂₃`.
* `card_Nrm`: the normalizer of `⟨g₂⟩` in `M₂₃` has order `253`.
* `eq_M23_of_transitive`: a subgroup of `M₂₃` that is transitive on the 23 points and
  contains an element `x` with `x ^ 253 ≠ 1` is `M₂₃`.

The papers take the last statement from the list of maximal subgroups of `M₂₃` in the
ATLAS (every maximal subgroup other than `23 : 11` is intransitive).  The proof here does
not use that list.  A transitive subgroup has order divisible by 23, so after a
conjugation it contains `g₂`.  If it does not normalize `⟨g₂⟩`, it contains a second
subgroup of order 23, and the statement reduces to the first one.

For the first statement, call the element of a subgroup of order 23 that sends the point
`0` to `g₂ 0` its marked generator.  The normalizer `N` of `⟨g₂⟩` (order 253) acts on the
subgroups of order 23 by conjugation.  `M23.Data.sylReps` lists 163 marked generators `y`,
each with a word in `g₂` and `y` equal to `g₁`.  The kernel computes the orbit of each
under `N` (`M23.TransitiveCheck`): the 163 orbits are disjoint, do not contain `⟨g₂⟩`, and
have `40319` elements in all.  Since `M₂₃` has at most `|M₂₃| / 253 = 40320` subgroups of
order 23, every one other than `⟨g₂⟩` is conjugate under `N` to a listed one, and
conjugation by `N` preserves the property of generating `M₂₃` together with `g₂`.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Index
import M23.TransitiveCheck

namespace Mathieu

open M23.Kit M23.Data

/-! ### Digits -/

theorem packA_succ (F : ℕ → ℕ) (m : ℕ) : packA F (m + 1) = packA F m * 32 + F m := by
  show (packA F m) <<< 5 + F m = _
  rw [Nat.shiftLeft_eq]

theorem packA_congr {F F' : ℕ → ℕ} (m : ℕ) (h : ∀ j < m, F j = F' j) :
    packA F m = packA F' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [packA_succ, packA_succ, h m (Nat.lt_succ_self m),
      ih fun j hj => h j (Nat.lt_succ_of_lt hj)]

theorem packA_inj {F F' : ℕ → ℕ} (m : ℕ) (hF : ∀ j < m, F j < 32) (hF' : ∀ j < m, F' j < 32)
    (h : packA F m = packA F' m) : ∀ j < m, F j = F' j := by
  induction m with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    rw [packA_succ, packA_succ] at h
    have h1 := hF m (Nat.lt_succ_self m)
    have h2 := hF' m (Nat.lt_succ_self m)
    have h3 : packA F m = packA F' m := by omega
    have h4 : F m = F' m := by omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih (fun j hj => hF j (Nat.lt_succ_of_lt hj))
        (fun j hj => hF' j (Nat.lt_succ_of_lt hj)) h3 j hj
    · exact h4

theorem ap_add_low {P d m j : ℕ} (hj : j ≤ m) : ap (P + d * 32 ^ (m + 1)) j = ap P j := by
  rw [ap_eq, ap_eq]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : d * 32 ^ (j + t + 1) = 32 ^ j * (32 * (d * 32 ^ t)) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem ap_add_top {P d m : ℕ} (hP : P < 32 ^ (m + 1)) (hd : d < 32) :
    ap (P + d * 32 ^ (m + 1)) (m + 1) = d := by
  rw [ap_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hP, zero_add,
    Nat.mod_eq_of_lt hd]

theorem packU_succ (y q m : ℕ) :
    packU y q (m + 1) = packU y q m + ap y (ap (packU y q m) m) * 32 ^ (m + 1) := by
  show packU y q m + (ap y (ap (packU y q m) m)) <<< (5 * (m + 1)) = _
  rw [Nat.shiftLeft_eq, pow_mul]
  norm_num

/-- The digits of `packU y q m` are `q, y q, y² q, …`. -/
theorem packU_spec (y q : ℕ) (hq : q < 32) (m : ℕ) :
    packU y q m < 32 ^ (m + 1) ∧ ∀ j ≤ m, ap (packU y q m) j = iterAp y j q := by
  induction m with
  | zero =>
    have e : packU y q 0 = q := rfl
    rw [e]
    refine ⟨by simpa using hq, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [ap_eq]
    show q / 32 ^ 0 % 32 = q
    rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hq]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [packU_succ]
    have hd : ap y (ap (packU y q m) m) < 32 := ap_lt _ _
    refine ⟨?_, fun j hj => ?_⟩
    · have h3 : ap y (ap (packU y q m) m) * 32 ^ (m + 1) ≤ 31 * 32 ^ (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ 32 (m + 1)]
      omega
    · rcases Nat.lt_or_ge j (m + 1) with h | h
      · rw [ap_add_low (by omega), h2 j (by omega)]
      · obtain rfl : j = m + 1 := by omega
        rw [ap_add_top h1 hd, h2 m le_rfl]
        rfl

theorem findK_spec (U t : ℕ) (m : ℕ) (h : ∃ j, 1 ≤ j ∧ j ≤ m ∧ ap U j = t) :
    1 ≤ findK U t m ∧ findK U t m ≤ m ∧ ap U (findK U t m) = t := by
  induction m with
  | zero =>
    obtain ⟨j, h1, h2, _⟩ := h
    omega
  | succ m ih =>
    have e : findK U t (m + 1) =
        bif Nat.beq (ap U (m + 1)) t then m + 1 else findK U t m := rfl
    rw [e]
    cases hb : Nat.beq (ap U (m + 1)) t with
    | true =>
      simp only [Bool.cond_true]
      exact ⟨by omega, le_rfl, nat_beq_iff.mp hb⟩
    | false =>
      simp only [Bool.cond_false]
      obtain ⟨j, h1, h2, h3⟩ := h
      have hj : j ≠ m + 1 := by
        rintro rfl
        rw [nat_beq_iff.mpr h3] at hb
        cases hb
      obtain ⟨a, b, c⟩ := ih ⟨j, h1, by omega, h3⟩
      exact ⟨a, by omega, c⟩

/-! ### Permutations of order 23 -/

/-- A permutation of order 23. -/
def Is23 (y : P23) : Prop := y ^ 23 = 1 ∧ y ≠ 1

/-- A permutation of order 23 carries every point to every other by a power. -/
theorem Is23.reach {y : P23} (hy : Is23 y) (a b : Fin 23) : ∃ j < 23, (y ^ j) a = b := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have ho : orderOf y = 23 := orderOf_eq_prime hy.1 hy.2
  have hc : y.IsCycle := Equiv.Perm.isCycle_of_prime_order' (by rw [ho]; norm_num)
    (by rw [ho]; simp)
  have hs : y.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← hc.orderOf, ho]
    simp
  have hm : ∀ x, y x ≠ x := fun x => Equiv.Perm.mem_support.mp (hs ▸ Finset.mem_univ x)
  obtain ⟨i, hi⟩ := hc.sameCycle (hm a) (hm b)
  have h0 : 0 ≤ i % 23 := Int.emod_nonneg _ (by norm_num)
  have h1 : i % 23 < 23 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨(i % 23).toNat, by omega, ?_⟩
  rw [← hi, zpow_eq_zpow_emod' i hy.1, ← zpow_natCast, Int.toNat_of_nonneg h0]
  rfl

theorem Is23.conj {y : P23} (hy : Is23 y) (n : P23) : Is23 (n * y * n⁻¹) :=
  ⟨by rw [conj_pow, hy.1, mul_one, mul_inv_cancel], fun h => hy.2 (conj_eq_one_iff.mp h)⟩

theorem Is23.of_mem {y w : P23} (hy : Is23 y) (hw : w ∈ Subgroup.zpowers y) (hw1 : w ≠ 1) :
    Is23 w := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  refine ⟨?_, hw1⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy.1, one_zpow]

/-- In a group of prime order every element other than `1` is a generator. -/
theorem mem_zpowers_symm {G : Type*} [Group G] {a b : G} (ha : a ^ 23 = 1)
    (hb : b ∈ Subgroup.zpowers a) (hb1 : b ≠ 1) : a ∈ Subgroup.zpowers b := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have ha1 : a ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hb
    exact hb1 hb
  have hc : Nat.card (Subgroup.zpowers a) = 23 := by
    rw [Nat.card_zpowers, orderOf_eq_prime ha ha1]
  have key := mem_zpowers_of_prime_card (G := Subgroup.zpowers a) hc (g := ⟨b, hb⟩)
    (g' := ⟨a, Subgroup.mem_zpowers a⟩) (fun h => hb1 (congrArg Subtype.val h))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp key
  exact Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa using congrArg Subtype.val hm⟩

theorem Is23.zpowers_eq {y w : P23} (hy : Is23 y) (hw : w ∈ Subgroup.zpowers y) (hw1 : w ≠ 1) :
    Subgroup.zpowers w = Subgroup.zpowers y :=
  le_antisymm (Subgroup.zpowers_le.mpr hw)
    (Subgroup.zpowers_le.mpr (mem_zpowers_symm hy.1 hw hw1))

theorem exists_pow_of_mem_zpowers {a v : P23} (ha : a ^ 23 = 1)
    (hv : v ∈ Subgroup.zpowers a) : ∃ k : ℕ, v = a ^ k := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  refine ⟨(z % 23).toNat, ?_⟩
  rw [zpow_eq_zpow_emod' z ha, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  rfl

theorem conj_mem_zpowers {a v : P23} (c : P23) (hv : v ∈ Subgroup.zpowers a) :
    c * v * c⁻¹ ∈ Subgroup.zpowers (c * a * c⁻¹) := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  exact Subgroup.mem_zpowers_iff.mpr ⟨z, conj_zpow⟩

/-- A power of a permutation of order 23 that fixes a point is the identity. -/
theorem Is23.eq_one_of_fix {y v : P23} (hy : Is23 y) (hv : v ∈ Subgroup.zpowers y)
    {a : Fin 23} (ha : v a = a) : v = 1 := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  refine Equiv.Perm.ext fun b => ?_
  obtain ⟨j, -, rfl⟩ := hy.reach a b
  have hc : y ^ z * y ^ j = y ^ j * y ^ z := by
    rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
  have := congrArg (fun f : P23 => f a) hc
  simp only [Equiv.Perm.mul_apply] at this
  rw [this, ha]
  rfl

theorem is23_g₂ : Is23 g₂ := ⟨g₂_pow, g₂_ne_one⟩

theorem g₂_zero_ne : g₂ 0 ≠ 0 := fun h =>
  g₂_ne_one (is23_g₂.eq_one_of_fix (Subgroup.mem_zpowers g₂) h)

theorem mark_ne_one {w : P23} (h0 : w 0 = g₂ 0) : w ≠ 1 := by
  rintro rfl
  exact g₂_zero_ne h0.symm

/-- Every subgroup of order 23 has an element sending `0` to `g₂ 0`. -/
theorem Is23.exists_mark {y : P23} (hy : Is23 y) : ∃ w ∈ Subgroup.zpowers y, w 0 = g₂ 0 := by
  obtain ⟨j, -, hj⟩ := hy.reach 0 (g₂ 0)
  exact ⟨y ^ j, Subgroup.npow_mem_zpowers y j, hj⟩

/-- Two elements of a subgroup of order 23 that agree at `0` are equal. -/
theorem Is23.mark_unique {y w w' : P23} (hy : Is23 y) (hw : w ∈ Subgroup.zpowers y)
    (hw' : w' ∈ Subgroup.zpowers y) (h0 : w 0 = w' 0) : w = w' := by
  have h1 : (w⁻¹ * w') 0 = 0 := by
    rw [Equiv.Perm.mul_apply, ← h0]
    exact w.symm_apply_apply 0
  exact inv_mul_eq_one.mp
    (hy.eq_one_of_fix (Subgroup.mul_mem _ (Subgroup.inv_mem _ hw) hw') h1)

/-! ### Labels -/

/-- The number made of the points `0, w 0, w² 0, …`. -/
noncomputable def cyc (w : P23) : ℕ := packA (fun j => (((w ^ j) 0 : Fin 23) : ℕ)) 23

theorem cyc_inj {w w' : P23} (hw : Is23 w) (hw' : Is23 w') (h : cyc w = cyc w') : w = w' := by
  have hd : ∀ j < 23, (w ^ j) 0 = (w' ^ j) 0 := fun j hj =>
    Fin.ext (packA_inj 23 (fun j _ => lt_trans (Fin.isLt _) (by norm_num))
      (fun j _ => lt_trans (Fin.isLt _) (by norm_num)) h j hj)
  refine Equiv.Perm.ext fun b => ?_
  obtain ⟨j, hj, rfl⟩ := hw.reach 0 b
  have e1 : w ((w ^ j) 0) = (w ^ (j + 1)) 0 := by rw [pow_succ', Equiv.Perm.mul_apply]
  have e2 : w' ((w' ^ j) 0) = (w' ^ (j + 1)) 0 := by rw [pow_succ', Equiv.Perm.mul_apply]
  rw [e1, hd j hj, e2]
  rcases Nat.lt_or_ge (j + 1) 23 with h1 | h1
  · exact hd (j + 1) h1
  · obtain rfl : j = 22 := by omega
    rw [hw.1, hw'.1]

/-- What `markLabel` computes: the number `cyc` of a power of the conjugate that sends
`0` to `g₂ 0`. -/
theorem markLabel_mark (n : P23) {y : P23} (hy : Is23 y) :
    ∃ w ∈ Subgroup.zpowers (n * y * n⁻¹), w 0 = g₂ 0 ∧
      markLabel (code n, code n⁻¹) (code y) = cyc w := by
  have hq : ap (code n⁻¹) 0 = ((n⁻¹ 0 : Fin 23) : ℕ) := ap_code_fin n⁻¹ 0
  have hp1 : p1 = ((g₂ 0 : Fin 23) : ℕ) := by
    rw [p1, ← code_g₂]
    exact ap_code_fin g₂ 0
  have ht : ap (code n⁻¹) p1 = ((n⁻¹ (g₂ 0) : Fin 23) : ℕ) := by
    rw [hp1, ap_code_fin]
  obtain ⟨U, hU⟩ : ∃ U, U = packU (code y) (ap (code n⁻¹) 0) 22 := ⟨_, rfl⟩
  have hUj : ∀ j ≤ 22, ap U j = (((y ^ j) (n⁻¹ 0) : Fin 23) : ℕ) := by
    intro j hj
    rw [hU, (packU_spec _ _ (ap_lt _ _) 22).2 j hj, hq, iterAp_code]
  obtain ⟨k, hk⟩ : ∃ k, k = findK U (ap (code n⁻¹) p1) 22 := ⟨_, rfl⟩
  obtain ⟨-, hk2, hk3⟩ := findK_spec U (ap (code n⁻¹) p1) 22 (by
    obtain ⟨j, hj, hj'⟩ := hy.reach (n⁻¹ 0) (n⁻¹ (g₂ 0))
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, Equiv.Perm.one_apply] at hj'
      exact g₂_zero_ne (n⁻¹.injective hj').symm
    exact ⟨j, by omega, by omega, by rw [hUj j (by omega), ht, hj']⟩)
  rw [← hk] at hk2 hk3
  have hyk : (y ^ k) (n⁻¹ 0) = n⁻¹ (g₂ 0) := by
    apply Fin.ext
    rw [← hUj k hk2, hk3, ht]
  refine ⟨(n * y * n⁻¹) ^ k, Subgroup.npow_mem_zpowers _ _, ?_, ?_⟩
  · rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hyk]
    exact n.apply_symm_apply _
  · have e : markLabel (code n, code n⁻¹) (code y) =
        packA (fun j => ap (code n) (ap U ((k * j) % 23))) 23 := by
      rw [hU, hk, hU]
      rfl
    rw [e]
    refine packA_congr 23 (fun j _ => ?_)
    have hlt : (k * j) % 23 < 23 := Nat.mod_lt _ (by norm_num)
    rw [hUj _ (by omega), ap_code_fin, ← pow_eq_pow_mod _ hy.1, ← pow_mul, conj_pow,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

/-- The label of the subgroup generated by a permutation of order 23. -/
noncomputable def lbl (y : P23) : ℕ := markLabel idPair (code y)

theorem lbl_spec {y : P23} (hy : Is23 y) :
    ∃ w ∈ Subgroup.zpowers y, w 0 = g₂ 0 ∧ lbl y = cyc w := by
  obtain ⟨w, hw, hw0, e⟩ := markLabel_mark 1 hy
  rw [inv_one, one_mul, mul_one] at hw
  rw [inv_one, code_one] at e
  exact ⟨w, hw, hw0, e⟩

/-- Two permutations of order 23 have the same label exactly when they generate the same
subgroup. -/
theorem lbl_eq_iff {y y' : P23} (hy : Is23 y) (hy' : Is23 y') :
    lbl y = lbl y' ↔ y ∈ Subgroup.zpowers y' := by
  obtain ⟨w, hw, hw0, e⟩ := lbl_spec hy
  obtain ⟨w', hw', hw0', e'⟩ := lbl_spec hy'
  have hw1 := mark_ne_one hw0
  have hw1' := mark_ne_one hw0'
  constructor
  · intro h
    have hww : w = w' := cyc_inj (hy.of_mem hw hw1) (hy'.of_mem hw' hw1') (by rw [← e, ← e', h])
    have h1 : y ∈ Subgroup.zpowers w := mem_zpowers_symm hy.1 hw hw1
    rw [hww] at h1
    exact (Subgroup.zpowers_le.mpr hw') h1
  · intro h
    have hww : w = w' :=
      hy'.mark_unique ((Subgroup.zpowers_le.mpr h) hw) hw' (hw0.trans hw0'.symm)
    rw [e, e', hww]

theorem markLabel_eq (n : P23) {y : P23} (hy : Is23 y) :
    markLabel (code n, code n⁻¹) (code y) = lbl (n * y * n⁻¹) := by
  obtain ⟨w, hw, hw0, e⟩ := markLabel_mark n hy
  obtain ⟨w', hw', hw0', e'⟩ := lbl_spec (hy.conj n)
  rw [e, e', (hy.conj n).mark_unique hw hw' (hw0.trans hw0'.symm)]

/-! ### The normalizer of `⟨g₂⟩` -/

/-- The normalizer of `⟨g₂⟩` in `M₂₃`. -/
def Nrm : Subgroup P23 where
  carrier := {x | x ∈ M23 ∧ x * g₂ * x⁻¹ ∈ Subgroup.zpowers g₂}
  one_mem' := ⟨M23.one_mem, by
    rw [one_mul, inv_one, mul_one]
    exact Subgroup.mem_zpowers g₂⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨M23.mul_mem ha hb, ?_⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hb'
    have e : a * b * g₂ * (a * b)⁻¹ = (a * g₂ * a⁻¹) ^ z := by
      rw [conj_zpow, hz]
      group
    rw [e]
    exact Subgroup.zpow_mem _ ha' z
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨M23.inv_mem ha, ?_⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp ha'
    have h2 : g₂ ∈ Subgroup.zpowers (a⁻¹ * g₂ * a⁻¹⁻¹) := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨z, ?_⟩
      rw [conj_zpow, hz]
      group
    exact mem_zpowers_symm (is23_g₂.conj a⁻¹).1 h2 g₂_ne_one

theorem mem_Nrm {x : P23} : x ∈ Nrm ↔ x ∈ M23 ∧ x * g₂ * x⁻¹ ∈ Subgroup.zpowers g₂ :=
  Iff.rfl

theorem Nrm_le : Nrm ≤ M23 := fun _ h => h.1

/-- The entries of `n0L` are the pairs of elements of the normalizer. -/
theorem n0L_sound {e : Pair} (he : e ∈ n0L) : ∃ n ∈ Nrm, e = (code n, code n⁻¹) := by
  have h := List.all_eq_true.mp n0L_check e he
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨ofPair _ _ h1, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_M23_iff, code_ofPair]
    exact h2
  · rw [memNat_iff, List.mem_map] at h3
    obtain ⟨j, -, hj⟩ := h3
    have e2 : ofPair _ _ h1 * g₂ * (ofPair _ _ h1)⁻¹ = g₂ ^ (j + 1) := by
      apply code_injective
      rw [← conjBy_code, code_ofPair, code_ofPair_inv, code_g₂, code_pow, code_g₂]
      exact hj.symm
    rw [e2]
    exact Subgroup.npow_mem_zpowers _ _
  · rw [code_ofPair, code_ofPair_inv]

/-- Every element of the normalizer is in `n0L`. -/
theorem n0L_complete {n : P23} (hn : n ∈ Nrm) : (code n, code n⁻¹) ∈ n0L := by
  obtain ⟨hM, hz⟩ := hn
  obtain ⟨k, hk⟩ := exists_pow_of_mem_zpowers g₂_pow hz
  obtain ⟨d, hd, hd0⟩ := is23_g₂.reach 0 (n 0)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (g₂ ^ d)⁻¹ * n := ⟨_, rfl⟩
  have hn2 : n * g₂ = g₂ ^ k * n := by
    rw [← hk]
    group
  have hμ0 : μ 0 = 0 := by
    rw [hμ, Equiv.Perm.mul_apply, ← hd0]
    exact (g₂ ^ d).symm_apply_apply 0
  have hμM : μ ∈ M23 := by
    rw [hμ]
    exact M23.mul_mem (M23.inv_mem (M23.pow_mem g₂_mem d)) hM
  have hμ2 : μ * g₂ = g₂ ^ (k % 23) * μ := by
    rw [← g₂_pow_mod]
    calc μ * g₂ = (g₂ ^ d)⁻¹ * (n * g₂) := by
          rw [hμ]
          group
      _ = (g₂ ^ d)⁻¹ * (g₂ ^ k * n) := by rw [hn2]
      _ = g₂ ^ k * ((g₂ ^ d)⁻¹ * n) := by group
      _ = g₂ ^ k * μ := by rw [hμ]
  have hk0 : k % 23 ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hμ2
    exact g₂_ne_one (mul_left_cancel (hμ2.trans (mul_one μ).symm))
  obtain ⟨j, hj⟩ : ∃ j, k % 23 = j + 1 := ⟨k % 23 - 1, by omega⟩
  have hj22 : j < 22 := by
    have := Nat.mod_lt k (show 23 > 0 by norm_num)
    omega
  rw [hj] at hμ2
  have hcode : code μ = canon dlog2 (powCode c2 (j + 1)) := by
    rw [← code_g₂, ← code_pow]
    exact code_eq_canon (by rw [code_g₂]; exact dlog2_ok) hμ2 hμ0
  have hc := all_range mu_check hj22
  simp only [Bool.and_eq_true, nat_beq_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, -⟩ := hc
  rw [← hcode] at hc1
  rw [hc1] at hc2
  have hinv : code μ⁻¹ = (muL.getD j idPair).2 := code_inv_of_isInvPair hc2
  have hpair : muL.getD j idPair = (code μ, code μ⁻¹) := Prod.ext hc1 hinv.symm
  have hsq : (code μ, code μ⁻¹) ∈ muSq := by
    have hs := all_range musq_check hj22
    rw [hpair, (mem_M23_iff μ).mp hμM] at hs
    simp only [Bool.not_true, Bool.false_or] at hs
    obtain ⟨f, hf, hf'⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, nat_beq_iff] at hf'
    have : f = (code μ, code μ⁻¹) := Prod.ext hf'.1.symm hf'.2.symm
    rw [← this]
    exact hf
  have hnμ : n = g₂ ^ d * μ := by
    rw [hμ]
    group
  refine List.mem_flatMap.mpr ⟨_, hsq, List.mem_map.mpr ⟨d, List.mem_range.mpr hd, ?_⟩⟩
  rw [mulPair, hnμ, mul_inv_rev, code_mul, code_mul, code_pow, code_g₂, ← inv_pow, code_pow,
    code_g₂_inv]

open Classical in
theorem card_Nrm_filter : (Finset.univ.filter (· ∈ Nrm)).card = 253 := by
  have himg : (Finset.univ.filter (· ∈ Nrm)).image M23.Kit.code = (n0L.map Prod.fst).toFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, n0L_complete hn, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨n, hn, rfl⟩ := n0L_sound he
      exact ⟨n, hn, rfl⟩
  rw [← Finset.card_image_of_injective _ code_injective, himg,
    List.toFinset_card_of_nodup (nodupB_spec n0L_nodup), List.length_map, n0L_length]

/-- The normalizer of `⟨g₂⟩` in `M₂₃` has order `253 = 23 · 11`. -/
theorem card_Nrm : Nat.card Nrm = 253 := by
  classical
  have h : (↑(Finset.univ.filter (· ∈ Nrm)) : Set P23) = (Nrm : Set P23) := by
    ext σ
    simp
  rw [← card_Nrm_filter, ← Set.ncard_coe_finset, h]
  exact Nat.card_coe_set_eq _

/-! ### At most `40320` subgroups of order 23 -/

open Classical in
/-- The elements of order 23 of `M₂₃` that send `0` to `g₂ 0`: one for each subgroup of
order 23. -/
noncomputable def Mk : Finset P23 :=
  Finset.univ.filter fun w => w ∈ M23 ∧ w ^ 23 = 1 ∧ w 0 = g₂ 0

theorem mem_Mk {w : P23} : w ∈ Mk ↔ w ∈ M23 ∧ w ^ 23 = 1 ∧ w 0 = g₂ 0 := by
  simp [Mk]

theorem card_Mk_le : Mk.card ≤ 40320 := by
  classical
  have hc : ∀ w : P23, ∃ c : P23, w ∈ Mk → c ∈ M23 ∧ w ∈ Subgroup.zpowers (c * g₂ * c⁻¹) := by
    intro w
    by_cases hw : w ∈ Mk
    · obtain ⟨hM, h23, -⟩ := mem_Mk.mp hw
      obtain ⟨h, hh, k, hk⟩ := exists_conj_pow_g₂ hM h23
      refine ⟨h⁻¹, fun _ => ⟨M23.inv_mem hh, Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩⟩⟩
      rw [zpow_natCast, conj_pow, ← hk]
      group
    · exact ⟨1, fun h => absurd h hw⟩
  choose c hc using hc
  have hmaps : ∀ p ∈ Mk ×ˢ Finset.univ.filter (· ∈ Nrm),
      c p.1 * p.2 ∈ Finset.univ.filter (· ∈ M23) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M23.mul_mem (hc p.1 hp1).1 (Nrm_le (Finset.mem_filter.mp hp2).2)⟩
  have hinj : Set.InjOn (fun p : P23 × P23 => c p.1 * p.2)
      ↑(Mk ×ˢ Finset.univ.filter (· ∈ Nrm)) := by
    rintro ⟨w, n⟩ hp ⟨w', n'⟩ hp' he
    obtain ⟨hw, hn⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hw', hn'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp')
    have hn := (Finset.mem_filter.mp hn).2
    have hn' := (Finset.mem_filter.mp hn').2
    simp only at he hw hw'
    have hI : Is23 (c w * g₂ * (c w)⁻¹) := is23_g₂.conj (c w)
    have hcw : c w' = c w * (n * n'⁻¹) := by
      rw [← mul_assoc, he]
      group
    have hm : n * n'⁻¹ ∈ Nrm := Nrm.mul_mem hn (Nrm.inv_mem hn')
    have h1 : c w' * g₂ * (c w')⁻¹ ∈ Subgroup.zpowers (c w * g₂ * (c w)⁻¹) := by
      have := conj_mem_zpowers (c w) hm.2
      have e : c w * (n * n'⁻¹ * g₂ * (n * n'⁻¹)⁻¹) * (c w)⁻¹ = c w' * g₂ * (c w')⁻¹ := by
        rw [hcw]
        group
      rwa [e] at this
    have hww : w = w' := hI.mark_unique (hc w hw).2
      ((Subgroup.zpowers_le.mpr h1) (hc w' hw').2)
      ((mem_Mk.mp hw).2.2.trans (mem_Mk.mp hw').2.2.symm)
    subst hww
    exact Prod.ext rfl (mul_left_cancel he)
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, card_Nrm_filter, card_M23_filter] at this
  exact Nat.le_of_mul_le_mul_right (this.trans_eq (by norm_num)) (by norm_num : 0 < 253)

/-! ### The orbits -/

theorem all_of_chunks {α : Type*} {p : α → Bool} {l : List α} {c n : ℕ} (hc : 0 < c)
    (hlen : l.length ≤ c * n) (h : ∀ k < n, ((l.drop (c * k)).take c).all p = true) :
    ∀ x ∈ l, p x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hk : i / c < n := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi hlen)
  have hdm := Nat.div_add_mod i c
  have hmod := Nat.mod_lt i hc
  have hlt : i % c < ((l.drop (c * (i / c))).take c).length := by
    rw [List.length_take, List.length_drop]
    omega
  have e : ((l.drop (c * (i / c))).take c)[i % c] = l[i] := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
  rw [← e]
  exact List.all_eq_true.mp (h (i / c) hk) _ (List.getElem_mem hlt)

theorem repOK_all : ∀ r ∈ sylReps, repOK r = true := by
  refine all_of_chunks (c := 21) (n := 8) (by norm_num) (by rw [sylReps_length]; norm_num) ?_
  intro k hk
  interval_cases k
  exacts [orb_chunk0, orb_chunk1, orb_chunk2, orb_chunk3, orb_chunk4, orb_chunk5, orb_chunk6,
    orb_chunk7]

theorem bmin_spec (x m : ℕ) :
    (bif Nat.blt x m then x else m) ≤ m ∧ (bif Nat.blt x m then x else m) ≤ x ∧
      ((bif Nat.blt x m then x else m) = m ∨ (bif Nat.blt x m then x else m) = x) := by
  cases hb : Nat.blt x m with
  | false =>
    have : ¬ x < m := fun h => by
      rw [nat_blt_iff.mpr h] at hb
      cases hb
    show m ≤ m ∧ m ≤ x ∧ (m = m ∨ m = x)
    exact ⟨le_rfl, by omega, Or.inl rfl⟩
  | true =>
    have := nat_blt_iff.mp hb
    show x ≤ m ∧ x ≤ x ∧ (x = m ∨ x = x)
    exact ⟨by omega, le_rfl, Or.inr rfl⟩

theorem minL_spec : ∀ (l : List ℕ) (m : ℕ),
    minL l m ≤ m ∧ (∀ x ∈ l, minL l m ≤ x) ∧ (minL l m = m ∨ minL l m ∈ l)
  | [], m => ⟨le_rfl, fun x hx => absurd hx List.not_mem_nil, Or.inl rfl⟩
  | x :: l, m => by
    obtain ⟨h1, h2, h3⟩ := minL_spec l (bif Nat.blt x m then x else m)
    obtain ⟨b1, b2, b3⟩ := bmin_spec x m
    have hstep : minL (x :: l) m = minL l (bif Nat.blt x m then x else m) := rfl
    rw [hstep]
    generalize (bif Nat.blt x m then x else m) = m' at *
    refine ⟨by omega, fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact h2 z hz
    · rcases h3 with h3 | h3
      · rcases b3 with b3 | b3
        · exact Or.inl (h3.trans b3)
        · exact Or.inr (by rw [h3, b3]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h3)

theorem labelOf_le {O : List ℕ} {x : ℕ} (hx : x ∈ O) : labelOf O ≤ x :=
  (minL_spec O _).2.1 x hx

theorem labelOf_mem : ∀ {O : List ℕ}, O ≠ [] → labelOf O ∈ O
  | [], h => absurd rfl h
  | a :: t, _ => by
    rcases (minL_spec (a :: t) ((a :: t).headD 0)).2.2 with h | h
    · rw [labelOf, h]
      exact List.mem_cons_self
    · exact h

/-- Two lists with the same entries have the same least entry. -/
theorem labelOf_eq {O O' : List ℕ} (hO : O ≠ []) (hO' : O' ≠ []) (h : ∀ z ∈ O, z ∈ O')
    (h' : ∀ z ∈ O', z ∈ O) : labelOf O = labelOf O' :=
  le_antisymm (labelOf_le (h' _ (labelOf_mem hO'))) (labelOf_le (h _ (labelOf_mem hO)))

theorem n0L_cons : ∃ t, n0L = idPair :: t := List.head?_eq_some_iff.mp n0L_head

theorem orbL_ne_nil (y : ℕ) : orbL y ≠ [] := by
  obtain ⟨t, ht⟩ := n0L_cons
  rw [orbL, ht]
  exact List.cons_ne_nil _ _

/-- The list `orbL` has the labels of the conjugates under the normalizer. -/
theorem mem_orbL {y : P23} (hy : Is23 y) {x : ℕ} :
    x ∈ orbL (code y) ↔ ∃ n ∈ Nrm, x = lbl (n * y * n⁻¹) := by
  rw [orbL, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨n, hn, rfl⟩ := n0L_sound he
    exact ⟨n, hn, markLabel_eq n hy⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, n0L_complete hn, markLabel_eq n hy⟩

/-- Two orbits with a common label have the same labels. -/
theorem orbL_subset {y y' : P23} (hy : Is23 y) (hy' : Is23 y') {x : ℕ}
    (hx : x ∈ orbL (code y)) (hx' : x ∈ orbL (code y')) :
    ∀ z ∈ orbL (code y), z ∈ orbL (code y') := by
  obtain ⟨n, hn, rfl⟩ := (mem_orbL hy).mp hx
  obtain ⟨n', hn', e⟩ := (mem_orbL hy').mp hx'
  have h1 : n * y * n⁻¹ ∈ Subgroup.zpowers (n' * y' * n'⁻¹) :=
    (lbl_eq_iff (hy.conj n) (hy'.conj n')).mp e
  intro z hz
  obtain ⟨n₁, hn₁, rfl⟩ := (mem_orbL hy).mp hz
  refine (mem_orbL hy').mpr
    ⟨n₁ * n⁻¹ * n', Nrm.mul_mem (Nrm.mul_mem hn₁ (Nrm.inv_mem hn)) hn', ?_⟩
  rw [lbl_eq_iff (hy.conj n₁) (hy'.conj _)]
  have h2 := conj_mem_zpowers (n₁ * n⁻¹) h1
  have e1 : n₁ * n⁻¹ * (n * y * n⁻¹) * (n₁ * n⁻¹)⁻¹ = n₁ * y * n₁⁻¹ := by group
  have e2 : n₁ * n⁻¹ * (n' * y' * n'⁻¹) * (n₁ * n⁻¹)⁻¹ =
      n₁ * n⁻¹ * n' * y' * (n₁ * n⁻¹ * n')⁻¹ := by group
  rwa [e1, e2] at h2

/-- If the label of the subgroup itself does not occur a second time in its orbit, the
253 labels are distinct. -/
theorem orbL_nodup {y : P23} (hy : Is23 y)
    (hc : memNat ((orbL (code y)).headD 0) (orbL (code y)).tail = false) :
    (orbL (code y)).Nodup := by
  obtain ⟨t, ht⟩ := n0L_cons
  have hnd : n0L.Nodup := (nodupB_spec n0L_nodup).of_map _
  show (n0L.map fun e => markLabel e (code y)).Nodup
  refine List.Nodup.map_on ?_ hnd
  intro e he e' he' hee
  obtain ⟨n, hn, rfl⟩ := n0L_sound he
  obtain ⟨n', hn', rfl⟩ := n0L_sound he'
  have hee' : markLabel (code n, code n⁻¹) (code y) = markLabel (code n', code n'⁻¹) (code y) :=
    hee
  rw [markLabel_eq n hy, markLabel_eq n' hy, lbl_eq_iff (hy.conj n) (hy.conj n')] at hee'
  by_contra hne
  have hmN : n'⁻¹ * n ∈ Nrm := Nrm.mul_mem (Nrm.inv_mem hn') hn
  have hm1 : n'⁻¹ * n ≠ 1 := by
    intro h
    apply hne
    rw [inv_mul_eq_one.mp h]
  have hmem : (code (n'⁻¹ * n), code (n'⁻¹ * n)⁻¹) ∈ t := by
    have := n0L_complete hmN
    rw [ht, List.mem_cons] at this
    rcases this with h | h
    · exfalso
      apply hm1
      apply code_injective
      rw [code_one]
      exact congrArg Prod.fst h
    · exact h
  have hlab : markLabel (code (n'⁻¹ * n), code (n'⁻¹ * n)⁻¹) (code y) =
      markLabel idPair (code y) := by
    rw [markLabel_eq _ hy]
    show _ = lbl y
    rw [lbl_eq_iff (hy.conj _) hy]
    have h2 := conj_mem_zpowers n'⁻¹ hee'
    have e1 : n'⁻¹ * (n * y * n⁻¹) * n'⁻¹⁻¹ = n'⁻¹ * n * y * (n'⁻¹ * n)⁻¹ := by group
    have e2 : n'⁻¹ * (n' * y * n'⁻¹) * n'⁻¹⁻¹ = y := by group
    rwa [e1, e2] at h2
  have hin : memNat ((orbL (code y)).headD 0) (orbL (code y)).tail = true := by
    rw [memNat_iff]
    simp only [orbL, ht, List.map_cons, List.headD_cons, List.tail_cons]
    exact List.mem_map.mpr ⟨_, hmem, hlab⟩
  rw [hc] at hin
  cases hin

/-- The product `a ^ e₀ * b ^ e₁ * a ^ e₂ * …` of alternating powers. -/
def wordProd (a b : P23) : List ℕ → P23
  | [] => 1
  | e :: rest => a ^ e * wordProd b a rest

theorem evalW_code (a b : P23) (l : List ℕ) :
    evalW (code a) (code b) l = code (wordProd a b l) := by
  induction l generalizing a b with
  | nil => exact code_one.symm
  | cons e rest ih => rw [evalW, wordProd, code_mul, code_pow, ih]

theorem wordProd_mem {H : Subgroup P23} {a b : P23} (ha : a ∈ H) (hb : b ∈ H) (l : List ℕ) :
    wordProd a b l ∈ H := by
  induction l generalizing a b with
  | nil => exact H.one_mem
  | cons e rest ih => exact H.mul_mem (H.pow_mem ha e) (ih hb ha)

/-- What the checks say about an entry of `sylReps`. -/
theorem rep_facts {r : Pair × ℕ × List ℕ × ℕ} (hr : r ∈ sylReps) :
    ∃ y : P23, code y = r.1.1 ∧ y ∈ M23 ∧ Is23 y ∧ g₁ ∈ Subgroup.closure {g₂, y} ∧
      lab2 ∉ orbL (code y) ∧ ((orbL (code y)).take r.2.1).Nodup ∧
      labelOf (orbL (code y)) = r.2.2.2 := by
  have h := List.all_eq_true.mp sylReps_check r hr
  simp only [Bool.and_eq_true, nat_beq_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hy0 : (ofPair _ _ h1) 0 = g₂ 0 := by
    apply Fin.ext
    have a1 := ap_code_fin (ofPair _ _ h1) 0
    have a2 := ap_code_fin g₂ 0
    rw [code_ofPair] at a1
    rw [code_g₂] at a2
    rw [← a1, ← a2]
    exact h4
  have hI : Is23 (ofPair _ _ h1) := by
    refine ⟨?_, mark_ne_one hy0⟩
    apply code_injective
    rw [code_pow, code_ofPair, code_one]
    exact h3
  have hok := repOK_all r hr
  rw [repOK, orbitOK, ← code_ofPair _ _ h1] at hok
  simp only [Bool.and_eq_true, nat_beq_iff, Bool.not_eq_true'] at hok
  obtain ⟨⟨k1, k2⟩, k3⟩ := hok
  refine ⟨ofPair _ _ h1, code_ofPair _ _ _, ?_, hI, ?_, ?_, ?_, k3⟩
  · rw [mem_M23_iff, code_ofPair]
    exact h2
  · have e : g₁ = wordProd g₂ (ofPair _ _ h1) r.2.2.1 := by
      apply code_injective
      rw [← evalW_code, code_g₂, code_ofPair, code_g₁]
      exact h5.symm
    rw [e]
    exact wordProd_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) _
  · intro hmem
    rw [memNat_iff.mpr hmem] at k1
    cases k1
  · cases hb : Nat.beq r.2.1 253 with
    | true =>
      rw [hb] at k2
      simp only [Bool.cond_true, Bool.not_eq_true'] at k2
      exact (orbL_nodup hI k2).sublist (List.take_sublist _ _)
    | false =>
      rw [hb] at k2
      simp only [Bool.cond_false] at k2
      exact nodupB_spec k2

theorem markedL_nodup : markedL.Nodup := by
  rw [markedL, List.nodup_cons]
  constructor
  · intro h
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, -, -, -, h1, -, -⟩ := rep_facts hr
    rw [← hy] at hx
    exact h1 (List.mem_of_mem_take hx)
  · rw [List.nodup_flatMap]
    constructor
    · intro r hr
      obtain ⟨y, hy, -, -, -, -, h2, -⟩ := rep_facts hr
      rw [← hy]
      exact h2
    · have hnd : (sylReps.map fun r => r.2.2.2).Nodup := nodupB_spec sylLabels_nodup
      have hp : sylReps.Pairwise (fun r s => r.2.2.2 ≠ s.2.2.2) := by
        rw [List.Nodup, List.pairwise_map] at hnd
        exact hnd
      refine hp.imp_of_mem ?_
      intro r s hr hs hne x hx hx'
      have hx : x ∈ (orbL r.1.1).take r.2.1 := hx
      have hx' : x ∈ (orbL s.1.1).take s.2.1 := hx'
      obtain ⟨y, hy, -, hI, -, -, -, hl⟩ := rep_facts hr
      obtain ⟨y', hy', -, hI', -, -, -, hl'⟩ := rep_facts hs
      rw [← hy] at hx
      rw [← hy'] at hx'
      have hx := List.mem_of_mem_take hx
      have hx' := List.mem_of_mem_take hx'
      apply hne
      rw [← hl, ← hl']
      exact labelOf_eq (orbL_ne_nil _) (orbL_ne_nil _) (orbL_subset hI hI' hx hx')
        (orbL_subset hI' hI hx' hx)

/-! ### Every subgroup of order 23 is in a listed orbit -/

/-- The property established for the elements of `Mk`: the element is `g₂`, or it lies in
a conjugate under the normalizer of a subgroup `⟨y⟩` with `g₁ ∈ ⟨g₂, y⟩`. -/
def Good (w : P23) : Prop :=
  w = g₂ ∨ ∃ y n : P23, y ∈ M23 ∧ Is23 y ∧ g₁ ∈ Subgroup.closure {g₂, y} ∧ n ∈ Nrm ∧
    w ∈ Subgroup.zpowers (n * y * n⁻¹)

theorem markedL_sub {x : ℕ} (hx : x ∈ markedL) : ∃ w ∈ Mk, Good w ∧ lbl w = x := by
  rw [markedL, List.mem_cons] at hx
  rcases hx with rfl | hx
  · refine ⟨g₂, mem_Mk.mpr ⟨g₂_mem, g₂_pow, rfl⟩, Or.inl rfl, ?_⟩
    rw [lbl, code_g₂, lab2]
  · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hyM, hI, hgen, -, -, -⟩ := rep_facts hr
    rw [← hy] at hx
    obtain ⟨n, hn, rfl⟩ := (mem_orbL hI).mp (List.mem_of_mem_take hx)
    obtain ⟨w, hw, hw0⟩ := (hI.conj n).exists_mark
    have hw1 : w ≠ 1 := mark_ne_one hw0
    have hw23 := (hI.conj n).of_mem hw hw1
    refine ⟨w, mem_Mk.mpr ⟨?_, hw23.1, hw0⟩, Or.inr ⟨y, n, hyM, hI, hgen, hn, hw⟩, ?_⟩
    · exact (Subgroup.zpowers_le.mpr
        (M23.mul_mem (M23.mul_mem hn.1 hyM) (M23.inv_mem hn.1))) hw
    · exact (lbl_eq_iff hw23 (hI.conj n)).mpr hw

theorem good_of_mem_Mk {w : P23} (hw : w ∈ Mk) : Good w := by
  classical
  have h1 : markedL.toFinset ⊆ (Mk.filter Good).image lbl := by
    intro x hx
    obtain ⟨w, hw, hg, rfl⟩ := markedL_sub (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hg⟩, rfl⟩
  have h2 : markedL.toFinset.card = 40320 := by
    rw [List.toFinset_card_of_nodup markedL_nodup, markedL_length]
  have h3 : Mk.card ≤ (Mk.filter Good).card := by
    have a := Finset.card_le_card h1
    have b := Finset.card_image_le (s := Mk.filter Good) (f := lbl)
    have d := card_Mk_le
    omega
  have h4 : Mk.filter Good = Mk :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h3
  rw [← h4] at hw
  exact (Finset.mem_filter.mp hw).2

/-! ### The theorems -/

/-- `g₂` and an element of order 23 of `M₂₃` outside `⟨g₂⟩` generate `M₂₃`. -/
theorem closure_eq_M23_of_pow_23 {y : P23} (hy : y ∈ M23) (h23 : y ^ 23 = 1)
    (hn : y ∉ Subgroup.zpowers g₂) : Subgroup.closure {g₂, y} = M23 := by
  have hy1 : y ≠ 1 := fun h => hn (h ▸ Subgroup.one_mem _)
  have hI : Is23 y := ⟨h23, hy1⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [g₂_mem, hy]
  obtain ⟨w, hw, hw0⟩ := hI.exists_mark
  have hw1 := mark_ne_one hw0
  have hwM : w ∈ Mk :=
    mem_Mk.mpr ⟨(Subgroup.zpowers_le.mpr hy) hw, (hI.of_mem hw hw1).1, hw0⟩
  have hg2 : g₂ ∈ Subgroup.closure {g₂, y} := Subgroup.subset_closure (by simp)
  have hyH : y ∈ Subgroup.closure {g₂, y} := Subgroup.subset_closure (by simp)
  have hwz : Subgroup.zpowers w = Subgroup.zpowers y := hI.zpowers_eq hw hw1
  rcases good_of_mem_Mk hwM with rfl | ⟨y₀, n, -, hy₀, hgen, hnN, hwn⟩
  · exact absurd (mem_zpowers_symm h23 hw g₂_ne_one) hn
  · have h1 : n * y₀ * n⁻¹ ∈ Subgroup.closure {g₂, y} := by
      have := mem_zpowers_symm (hy₀.conj n).1 hwn hw1
      rw [hwz] at this
      exact (Subgroup.zpowers_le.mpr hyH) this
    have h2 : n * g₂ * n⁻¹ ∈ Subgroup.closure {g₂, y} := (Subgroup.zpowers_le.mpr hg2) hnN.2
    have hK : Subgroup.closure {g₂, y₀} ≤
        (Subgroup.closure {g₂, y}).comap (MulAut.conj n).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h2, h1]
    have h3 : n * g₁ * n⁻¹ ∈ Subgroup.closure {g₂, y} := hK hgen
    have hM : M23 ≤ (Subgroup.closure {g₂, y}).comap (MulAut.conj n).toMonoidHom := by
      rw [M23, Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h3, h2]
    intro x hx
    have h4 : n * (n⁻¹ * x * n) * n⁻¹ ∈ Subgroup.closure {g₂, y} :=
      hM (M23.mul_mem (M23.mul_mem (M23.inv_mem hnN.1) hx) hnN.1)
    have e : n * (n⁻¹ * x * n) * n⁻¹ = x := by group
    rwa [e] at h4

/-- A subgroup of `M₂₃` that contains `g₂` and an element not normalizing `⟨g₂⟩` is
`M₂₃`. -/
theorem eq_M23_of_conj_not_mem {H : Subgroup P23} (hH : H ≤ M23) (hg : g₂ ∈ H) {x : P23}
    (hx : x ∈ H) (hxn : x * g₂ * x⁻¹ ∉ Subgroup.zpowers g₂) : H = M23 := by
  apply le_antisymm hH
  rw [← closure_eq_M23_of_pow_23 (y := x * g₂ * x⁻¹)
    (M23.mul_mem (M23.mul_mem (hH hx) g₂_mem) (M23.inv_mem (hH hx))) (is23_g₂.conj x).1 hxn,
    Subgroup.closure_le]
  rintro z (rfl | rfl)
  · exact hg
  · exact H.mul_mem (H.mul_mem hx hg) (H.inv_mem hx)

/-- A subgroup of `M₂₃` that is transitive on the 23 points and has an element whose order
does not divide `253` is `M₂₃`. -/
theorem eq_M23_of_transitive {H : Subgroup P23} (hH : H ≤ M23)
    (htr : ∀ i : Fin 23, ∃ σ ∈ H, σ 0 = i) {x : P23} (hx : x ∈ H) (hx253 : x ^ 253 ≠ 1) :
    H = M23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  -- the order of `H` is divisible by 23
  have h23 : 23 ∣ Nat.card H := by
    have horb : MulAction.orbit H (0 : Fin 23) = Set.univ := by
      ext i
      simp only [Set.mem_univ, iff_true]
      obtain ⟨σ, hσ, rfl⟩ := htr i
      exact ⟨⟨σ, hσ⟩, rfl⟩
    have := Subgroup.index_dvd_card (MulAction.stabilizer H (0 : Fin 23))
    rwa [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_fin] at this
  -- so `H` has an element `z` of order 23, conjugate to a power of `g₂`
  obtain ⟨⟨z, hz⟩, hzo⟩ := exists_prime_orderOf_dvd_card' (G := H) 23 h23
  have hz23 : z ^ 23 = 1 := by
    have := pow_orderOf_eq_one (⟨z, hz⟩ : H)
    rw [hzo] at this
    exact congrArg Subtype.val this
  have hz1 : z ≠ 1 := by
    rintro rfl
    have : orderOf (⟨1, hz⟩ : H) = 1 := orderOf_eq_one_iff.mpr rfl
    omega
  obtain ⟨h, hh, k, hk⟩ := exists_conj_pow_g₂ (hH hz) hz23
  have hI : Is23 (h * z * h⁻¹) := Is23.conj ⟨hz23, hz1⟩ h
  -- the conjugate `H'` of `H` contains `g₂`
  obtain ⟨H', hH'⟩ : ∃ H', H' = H.map (MulAut.conj h).toMonoidHom := ⟨_, rfl⟩
  have hmem : ∀ a ∈ H, h * a * h⁻¹ ∈ H' := fun a ha => by
    rw [hH']
    exact Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
  have hH'M : H' ≤ M23 := by
    rw [hH']
    rintro _ ⟨a, ha, rfl⟩
    exact M23.mul_mem (M23.mul_mem hh (hH ha)) (M23.inv_mem hh)
  have hg : g₂ ∈ H' := by
    have h1 : g₂ ^ k ≠ 1 := hk ▸ hI.2
    have h2 : g₂ ∈ Subgroup.zpowers (g₂ ^ k) :=
      mem_zpowers_symm g₂_pow (Subgroup.npow_mem_zpowers _ _) h1
    rw [← hk] at h2
    exact (Subgroup.zpowers_le.mpr (hmem z hz)) h2
  by_cases hN : H' ≤ Nrm
  · -- inside the normalizer every element has order dividing 253
    exfalso
    apply hx253
    have h1 := pow_card_eq_one' (G := Nrm) (x := ⟨h * x * h⁻¹, hN (hmem x hx)⟩)
    rw [card_Nrm] at h1
    have h2 : (h * x * h⁻¹) ^ 253 = 1 := congrArg Subtype.val h1
    rw [conj_pow] at h2
    exact conj_eq_one_iff.mp h2
  · -- otherwise `H' = M₂₃`, and then `H = M₂₃`
    obtain ⟨a, ha, haN⟩ : ∃ a ∈ H', a ∉ Nrm := by
      by_contra hcon
      push Not at hcon
      exact hN hcon
    have hH'eq : H' = M23 :=
      eq_M23_of_conj_not_mem hH'M hg ha fun hc => haN ⟨hH'M ha, hc⟩
    apply le_antisymm hH
    intro m hm
    have h1 : h * m * h⁻¹ ∈ H' := by
      rw [hH'eq]
      exact M23.mul_mem (M23.mul_mem hh hm) (M23.inv_mem hh)
    rw [hH'] at h1
    obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp h1
    have : a = m := by
      have h2 : h * a * h⁻¹ = h * m * h⁻¹ := hae
      exact mul_left_cancel (mul_right_cancel h2)
    rwa [← this]

end Mathieu
