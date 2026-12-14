/-
Codes of permutations.

`code σ` is the number whose `i`-th base 32 digit is `σ i`.  The map `code` is injective
and turns products into `comp`.  This is the bridge between `Equiv.Perm (Fin 23)` and the
arithmetic of `M23.Kit.Code` that the kernel evaluates.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Tactic
import M23.Kit.Code
import M23.Kit.Attr

namespace M23.Kit

/-- Permutations of 23 points. -/
abbrev P23 := Equiv.Perm (Fin 23)

/-! ### Boolean tests on numbers -/

@[simp] theorem nat_beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

@[simp] theorem nat_blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

/-! ### Digits -/

theorem ap_eq (x i : ℕ) : ap x i = x / 32 ^ i % 32 := by
  show (x >>> (5 * i)) &&& 31 = _
  rw [Nat.shiftRight_eq_div_pow, show (31 : ℕ) = 2 ^ 5 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  norm_num

theorem ap_lt (x i : ℕ) : ap x i < 32 := by
  rw [ap_eq]
  exact Nat.mod_lt _ (by norm_num)

theorem horner_succ (f : ℕ → ℕ) (k acc : ℕ) :
    horner f (k + 1) acc = horner f k (acc * 32 + f k) := by
  show horner f k (acc <<< 5 + f k) = _
  rw [Nat.shiftLeft_eq]

/-- The digits of `horner f k acc` are `f 0, …, f (k-1)`, then the digits of `acc`. -/
theorem ap_horner (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 32) (acc : ℕ) :
    (∀ i < k, ap (horner f k acc) i = f i) ∧ ∀ j, ap (horner f k acc) (k + j) = ap acc j := by
  induction k generalizing acc with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun j => by simp [horner]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (acc * 32 + f k)
    have hk : f k < 32 := hf k (Nat.lt_succ_self k)
    rw [horner_succ]
    refine ⟨fun i hi => ?_, fun j => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · have := h2 0
        rw [Nat.add_zero] at this
        rw [this, ap_eq]
        simp only [pow_zero, Nat.div_one]
        omega
    · have h3 := h2 (j + 1)
      have h4 : (acc * 32 + f k) / 32 = acc := by omega
      rw [show k + 1 + j = k + (j + 1) by omega, h3, ap_eq, ap_eq, pow_succ',
        ← Nat.div_div_eq_div_mul, h4]

theorem horner_congr {f g : ℕ → ℕ} (k : ℕ) (h : ∀ i < k, f i = g i) (acc : ℕ) :
    horner f k acc = horner g k acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [horner_succ, horner_succ, h k (Nat.lt_succ_self k)]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _

/-- `comp` composes digit maps. -/
theorem ap_comp (x y i : ℕ) (hi : i < 23) : ap (comp x y) i = ap x (ap y i) := by
  rw [comp_eq_compSpec]
  exact (ap_horner _ 23 (fun _ _ => ap_lt _ _) 0).1 i hi

/-! ### The code of a permutation -/

/-- The digit map of a permutation. -/
def dig (σ : P23) (i : ℕ) : ℕ := if h : i < 23 then (σ ⟨i, h⟩ : ℕ) else 0

theorem dig_fin (σ : P23) (i : Fin 23) : dig σ i = σ i := by
  simp [dig]

theorem dig_lt (σ : P23) (i : ℕ) : dig σ i < 32 := by
  unfold dig
  split
  · exact lt_trans (Fin.isLt _) (by norm_num)
  · norm_num

/-- The number whose `i`-th base 32 digit is `σ i`. -/
def code (σ : P23) : ℕ := horner (dig σ) 23 0

theorem ap_code (σ : P23) (i : ℕ) (hi : i < 23) : ap (code σ) i = dig σ i :=
  (ap_horner _ 23 (fun i _ => dig_lt σ i) 0).1 i hi

theorem ap_code_fin (σ : P23) (i : Fin 23) : ap (code σ) i = σ i := by
  rw [ap_code σ i i.isLt, dig_fin]

theorem ap_code_lt (σ : P23) (i : ℕ) (hi : i < 23) : ap (code σ) i < 23 := by
  have := ap_code_fin σ ⟨i, hi⟩
  simp only at this
  rw [this]
  exact Fin.isLt _

theorem code_injective : Function.Injective code := by
  intro σ τ h
  ext i
  rw [← ap_code_fin, ← ap_code_fin, h]

@[simp] theorem code_inj {σ τ : P23} : code σ = code τ ↔ σ = τ :=
  code_injective.eq_iff

@[codes] theorem code_mul (σ τ : P23) : code (σ * τ) = comp (code σ) (code τ) := by
  rw [comp_eq_compSpec]
  refine horner_congr 23 (fun i hi => ?_) 0
  have h1 : ap (code τ) i = τ ⟨i, hi⟩ := ap_code_fin τ ⟨i, hi⟩
  rw [h1, ap_code_fin]
  simp [dig, hi]

@[codes] theorem code_one : code 1 = idCode := by
  rw [idCode_eq]
  exact horner_congr 23 (fun i hi => by simp [dig, hi]) 0

theorem ap_idCode (i : ℕ) (hi : i < 23) : ap idCode i = i := by
  rw [← code_one, ap_code 1 i hi]
  simp [dig, hi]

/-- A map is determined by its code when the code has no digits beyond the 23rd. -/
theorem code_eq_of_ap {σ : P23} {x : ℕ} (hx : x = horner (ap x) 23 0)
    (h : ∀ i : Fin 23, ap x i = σ i) : code σ = x := by
  rw [hx]
  refine horner_congr 23 (fun i hi => ?_) 0
  rw [h ⟨i, hi⟩]
  simp [dig, hi]

/-! ### Permutations from codes -/

theorem isInvPair_spec {x y : ℕ} (h : isInvPair x y = true) :
    x = horner (ap x) 23 0 ∧ y = horner (ap y) 23 0 ∧
      ∀ i < 23, ap x i < 23 ∧ ap y i < 23 ∧ ap y (ap x i) = i ∧ ap x (ap y i) = i := by
  simp only [isInvPair, Bool.and_eq_true, nat_beq_iff, List.all_eq_true, List.mem_range,
    nat_blt_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, fun i hi => by
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3 i hi
    exact ⟨a, b, c, d⟩⟩

/-- The permutation with code `x`, given the code `y` of its inverse. -/
def ofPair (x y : ℕ) (h : isInvPair x y = true) : P23 where
  toFun i := ⟨ap x i, ((isInvPair_spec h).2.2 i i.isLt).1⟩
  invFun i := ⟨ap y i, ((isInvPair_spec h).2.2 i i.isLt).2.1⟩
  left_inv i := Fin.ext ((isInvPair_spec h).2.2 i i.isLt).2.2.1
  right_inv i := Fin.ext ((isInvPair_spec h).2.2 i i.isLt).2.2.2

theorem code_ofPair (x y : ℕ) (h : isInvPair x y = true) : code (ofPair x y h) = x :=
  code_eq_of_ap (isInvPair_spec h).1 fun _ => rfl

theorem code_ofPair_inv (x y : ℕ) (h : isInvPair x y = true) : code (ofPair x y h)⁻¹ = y :=
  code_eq_of_ap (isInvPair_spec h).2.1 fun _ => rfl

/-- Prove an identity between products of permutations with known codes: the two sides
have the same code, by a computation the kernel carries out. -/
macro "by_codes" : tactic =>
  `(tactic| (apply code_injective; simp only [codes]; decide +kernel))

/-- A pair of numbers is the pair of the permutation `σ`. -/
def IsPairOf (σ : P23) (e : Pair) : Prop := e = (code σ, code σ⁻¹)

theorem isPairOf_ofPair (x y : ℕ) (h : isInvPair x y = true) : IsPairOf (ofPair x y h) (x, y) := by
  rw [IsPairOf, code_ofPair, code_ofPair_inv]

theorem IsPairOf.swap {σ : P23} {e : Pair} (h : IsPairOf σ e) : IsPairOf σ⁻¹ (e.2, e.1) := by
  rw [IsPairOf] at h ⊢
  rw [h, inv_inv]

theorem IsPairOf.mul {σ τ : P23} {e f : Pair} (h : IsPairOf σ e) (h' : IsPairOf τ f) :
    IsPairOf (σ * τ) (mulPair e f) := by
  rw [IsPairOf] at h h' ⊢
  rw [h, h', mulPair, mul_inv_rev, code_mul, code_mul]

theorem isPairOf_one : IsPairOf 1 idPair := by
  rw [IsPairOf, inv_one, code_one, idPair]

theorem IsPairOf.injective {σ τ : P23} {e : Pair} (h : IsPairOf σ e) (h' : IsPairOf τ e) :
    σ = τ := by
  rw [IsPairOf] at h h'
  exact code_injective (congrArg Prod.fst (h.symm.trans h'))

end M23.Kit
