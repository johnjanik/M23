/-
What the functions of `M23.Kit.BitCode` compute.

`vec n m` is the vector of `𝔽₂^n` whose coordinates are the bits of `m`.  Exclusive or of
masks is addition of vectors, `actMask` is the permutation action, `popc` is the Hamming
weight and gives the standard form, and `comb` runs through the span of a list of masks.
-/
import M23.Kit.Perm
import M23.Kit.BitCode
import M23.PerfectCode

namespace M23.Kit

open PermModule

local notation "𝔽" => ZMod 2

/-! ### Bits -/

theorem tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  show Nat.beq ((m >>> i) &&& 1) 1 = true ↔ _
  rw [nat_beq_iff, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem testBit_step (acc : ℕ) (b : Bool) (j : ℕ) :
    (acc <<< 1 + cond b 1 0).testBit j = if j = 0 then b else acc.testBit (j - 1) := by
  have h : acc <<< 1 + cond b 1 0 = Nat.bit b acc := by
    rw [Nat.bit_val, Nat.shiftLeft_eq]
    cases b <;> simp [Nat.mul_comm]
  rw [h]
  cases j with
  | zero => simp
  | succ j => simp [Nat.testBit_bit_succ]

theorem testBit_packBits (f : ℕ → Bool) (k acc i : ℕ) :
    (packBits f k acc).testBit i = if i < k then f i else acc.testBit (i - k) := by
  induction k generalizing acc with
  | zero => simp [packBits]
  | succ k ih =>
    show (packBits f k (acc <<< 1 + cond (f k) 1 0)).testBit i = _
    rw [ih, testBit_step]
    by_cases h1 : i < k
    · simp [h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = k
      · subst h2
        simp
      · have h3 : ¬ i < k + 1 := by omega
        have h4 : i - k ≠ 0 := by omega
        have h5 : i - k - 1 = i - (k + 1) := by omega
        simp [h1, h3, h4, h5]

theorem testBit_actMask (y m i : ℕ) (hi : i < 23) :
    (actMask y m).testBit i = m.testBit (ap y i) := by
  unfold actMask
  rw [testBit_packBits]
  simp [hi, tb_eq]

theorem popc_eq (m k : ℕ) :
    popc m k = ∑ i ∈ Finset.range k, if m.testBit i then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← tb_eq]
    show popc m k + cond (tb m k) 1 0 = _
    cases tb m k <;> rfl

/-! ### Vectors -/

/-- The vector whose coordinates are the bits of `m`. -/
def vec (n m : ℕ) : Fin n → 𝔽 := fun i => if m.testBit i then 1 else 0

theorem vec_zero (n : ℕ) : vec n 0 = 0 := by
  funext i
  simp [vec]

theorem vec_xor (n m m' : ℕ) : vec n (m ^^^ m') = vec n m + vec n m' := by
  funext i
  simp only [vec, Nat.testBit_xor, Pi.add_apply]
  cases m.testBit i <;> cases m'.testBit i <;> decide

theorem vec_full (n : ℕ) : vec n (2 ^ n - 1) = one 𝔽 n := by
  funext i
  simp [vec, one, Nat.testBit_two_pow_sub_one]

theorem permRep_vec (σ : P23) (m : ℕ) :
    permRep 𝔽 23 σ (vec 23 m) = vec 23 (actMask (code σ⁻¹) m) := by
  funext i
  rw [permRep_apply]
  unfold vec
  rw [testBit_actMask _ _ _ i.isLt, ap_code_fin]

theorem hammingNorm_vec (n m : ℕ) : hammingNorm (vec n m) = popc m n := by
  rw [popc_eq, Finset.sum_range, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : m.testBit i = true <;> simp [vec, h]

theorem dot_vec (n m m' : ℕ) :
    dot 𝔽 n (vec n m) (vec n m') = ((popc (m &&& m') n : ℕ) : 𝔽) := by
  rw [popc_eq, Finset.sum_range, dot_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : m.testBit i = true <;> by_cases h' : m'.testBit i = true <;>
    simp [vec, Nat.testBit_and, h, h']

theorem dot_one_vec (n m : ℕ) : dot 𝔽 n (one 𝔽 n) (vec n m) = ((popc m n : ℕ) : 𝔽) := by
  rw [popc_eq, Finset.sum_range, dot_one, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : m.testBit i = true <;> simp [vec, h]

/-! ### Spans -/

theorem comb_nil (x : ℕ) : comb [] x = 0 := rfl

theorem comb_cons (b : ℕ) (L : List ℕ) (x : ℕ) :
    comb (b :: L) x = (if x.testBit 0 then b else 0) ^^^ comb L (x >>> 1) := by
  show Nat.xor (cond (tb x 0) b 0) (comb L (x >>> 1)) = _
  rw [tb_eq]
  cases x.testBit 0 <;> rfl

theorem comb_zero (L : List ℕ) : comb L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [comb_cons]; simp [ih]

theorem comb_xor (L : List ℕ) (x y : ℕ) : comb L (x ^^^ y) = comb L x ^^^ comb L y := by
  induction L generalizing x y with
  | nil => simp [comb_nil]
  | cons b L ih =>
    rw [comb_cons, comb_cons, comb_cons, Nat.shiftRight_xor_distrib, ih, Nat.testBit_xor]
    apply Nat.eq_of_testBit_eq
    intro i
    cases x.testBit 0 <;> cases y.testBit 0 <;> simp only [Nat.testBit_xor] <;>
      cases b.testBit i <;> cases (comb L (x >>> 1)).testBit i <;>
        cases (comb L (y >>> 1)).testBit i <;> simp

/-- The span of the vectors of a list of masks. -/
def spanL (n : ℕ) (L : List ℕ) : Submodule 𝔽 (Fin n → 𝔽) :=
  Submodule.span 𝔽 {v | ∃ b ∈ L, v = vec n b}

theorem vec_mem_spanL {n : ℕ} {L : List ℕ} {b : ℕ} (hb : b ∈ L) : vec n b ∈ spanL n L :=
  Submodule.subset_span ⟨b, hb, rfl⟩

theorem spanL_le_cons (n b : ℕ) (L : List ℕ) : spanL n L ≤ spanL n (b :: L) :=
  Submodule.span_mono (by
    rintro v ⟨c, hc, rfl⟩
    exact ⟨c, List.mem_cons_of_mem _ hc, rfl⟩)

/-- Every `comb` is in the span. -/
theorem vec_comb_mem (n : ℕ) (L : List ℕ) (x : ℕ) : vec n (comb L x) ∈ spanL n L := by
  induction L generalizing x with
  | nil =>
    rw [comb_nil, vec_zero]
    exact Submodule.zero_mem _
  | cons b L ih =>
    rw [comb_cons, vec_xor]
    refine Submodule.add_mem _ ?_ (spanL_le_cons n b L (ih _))
    split
    · exact vec_mem_spanL List.mem_cons_self
    · rw [vec_zero]
      exact Submodule.zero_mem _

theorem exists_comb_eq (L : List ℕ) {b : ℕ} (hb : b ∈ L) : ∃ x < 2 ^ L.length, comb L x = b := by
  induction L with
  | nil => simp at hb
  | cons c L ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨1, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]
        have := Nat.two_pow_pos L.length
        omega
      · rw [comb_cons]
        simp [comb_zero]
    · obtain ⟨x, hx, hxb⟩ := ih hb
      refine ⟨2 * x, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]
        omega
      · rw [comb_cons]
        have h1 : (2 * x).testBit 0 = false := by simp [Nat.testBit_zero]
        have h2 : (2 * x) >>> 1 = x := by
          rw [Nat.shiftRight_eq_div_pow]
          omega
        simp [h1, h2, hxb]

/-- Every vector of the span is a `comb`. -/
theorem exists_comb (n : ℕ) (L : List ℕ) {v : Fin n → 𝔽} (hv : v ∈ spanL n L) :
    ∃ x < 2 ^ L.length, v = vec n (comb L x) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨x, hx, hxb⟩ := exists_comb_eq L hb
    exact ⟨x, hx, by rw [hxb]⟩
  | zero => exact ⟨0, Nat.two_pow_pos _, by rw [comb_zero, vec_zero]⟩
  | add u w _ _ hu hw =>
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨x ^^^ y, Nat.xor_lt_two_pow hx hy, by rw [comb_xor, vec_xor]⟩
  | smul c u _ hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    have hc : c = 0 ∨ c = 1 := by
      revert c
      decide
    rcases hc with rfl | rfl
    · exact ⟨0, Nat.two_pow_pos _, by rw [comb_zero, vec_zero, zero_smul]⟩
    · exact ⟨x, hx, by rw [one_smul]⟩

theorem spanL_le {n : ℕ} {L : List ℕ} {T : Submodule 𝔽 (Fin n → 𝔽)}
    (h : ∀ b ∈ L, vec n b ∈ T) : spanL n L ≤ T :=
  Submodule.span_le.mpr (by
    rintro _ ⟨b, hb, rfl⟩
    exact h b hb)

/-- A subspace stable under a permutation contains the shifts of its vectors. -/
theorem shifts_mem {σ : P23} {T : Submodule 𝔽 (Fin 23 → 𝔽)}
    (hT : T ≤ T.comap (permRep 𝔽 23 σ)) :
    ∀ (k m : ℕ), vec 23 m ∈ T → ∀ b ∈ shifts (code σ⁻¹) k m, vec 23 b ∈ T
  | 0, _, _, b, hb => by simp [shifts] at hb
  | k + 1, m, hm, b, hb => by
    rw [shifts, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hm
    · refine shifts_mem hT k _ ?_ b hb
      rw [← permRep_vec]
      exact hT hm

/-- The entries of `shifts` are the images under the powers of the permutation. -/
theorem mem_shifts {σ : P23} : ∀ (k m b : ℕ), b ∈ shifts (code σ⁻¹) k m →
    ∃ j < k, vec 23 b = permRep 𝔽 23 (σ ^ j) (vec 23 m)
  | 0, _, _, h => by simp [shifts] at h
  | k + 1, m, b, h => by
    rw [shifts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, Nat.succ_pos k, by simp⟩
    · obtain ⟨j, hj, e⟩ := mem_shifts k _ b h
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [e, ← permRep_vec, pow_succ, Parabolic.map_mul_apply]

end M23.Kit
