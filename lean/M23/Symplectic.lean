/-
The stabilizer of a Lagrangian in `Sp₈(𝔽₂)` and Frobenius generators: the group step of
Theorem 2 of the four-qubit Clifford note (*Two Frobenius Generators for the Mod-2 Galois
Image of the Mathieu M23 Cover*).

`V = 𝔽₂⁸ = 𝔽₂⁴ ⊕ 𝔽₂⁴` carries the symplectic form `ω((x, z), (x', z')) = x · z' + z · x'`, and
`W = 𝔽₂⁴ ⊕ 0` is a Lagrangian.  `P` is the group of matrices that preserve `ω` and map `W`
into itself.

* **Structure** (`eq_D_mul_R`, `D_mem`, `R_mem_iff`): every element of `P` is `D(A) R(S)` with
  `D(A) = diag(A, A⁻ᵀ)`, `R(S) = [[1, S], [0, 1]]`, `A ∈ GL₄(𝔽₂)` and `S` symmetric, and
  `D(A) R(S) D(A)⁻¹ = R(A S Aᵀ)`.
* **Theorem 2, group step** (`closure_eq_P`): if `F, F' ∈ P` act on `W` with orders `15` and `7`,
  and `F'⁷ = R(w wᵀ)` for some `w ≠ 0`, then `F` and `F'` generate `P`.  The action on `W`
  generates `GL₄(𝔽₂)` by `GL4.eq_top_of_orders`; conjugating `R(w wᵀ)` gives every `R(v vᵀ)`,
  and these span the symmetric matrices.
* **The two representatives** (`closure_g_h`): `g = D(A)` and `h = D(B) R(E₁₁)`, with `A` the
  companion matrix of `t⁴ + t + 1` and `B` as in the note, generate `P`.

The arithmetic inputs of the note (point counts, good reduction, the Jordan block at `17`) are
what give the hypotheses on `F` and `F'`; they are not formalized.
-/
import M23.GL4

namespace Mathieu.Sp

open Matrix

local notation "𝔽" => ZMod 2

/-- Coordinates of `𝔽₂⁸ = 𝔽₂⁴ ⊕ 𝔽₂⁴`. -/
abbrev ι := Fin 4 ⊕ Fin 4

/-- `4 × 4` matrices over `𝔽₂`. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) 𝔽

/-- The Gram matrix of `ω((x, z), (x', z')) = x · z' + z · x'`. -/
def J : Matrix ι ι 𝔽 := fromBlocks 0 1 1 0

/-- The Lagrangian `W = 𝔽₂⁴ ⊕ 0`. -/
def W : Set (ι → 𝔽) := {v | ∀ j, v (Sum.inr j) = 0}

theorem J_mul_J : J * J = 1 := by simp [J, fromBlocks_multiply, fromBlocks_one]

theorem z2_add_eq_zero : ∀ x y : 𝔽, x + y = 0 ↔ x = y := by decide

theorem M4_add_eq_zero {a b : M4} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    ext i j
    exact (z2_add_eq_zero _ _).mp (by simpa using congrFun (congrFun h i) j)
  · rintro rfl
    ext i j
    simpa using (z2_add_eq_zero (a i j) (a i j)).mpr rfl

theorem M4_add_self (a : M4) : a + a = 0 := M4_add_eq_zero.mpr rfl

theorem M4_neg (a : M4) : -a = a := by
  ext i j
  simp [ZMod.neg_eq_self_mod_two]

/-- The matrix unit `E i j`. -/
def E (i j : Fin 4) : M4 := fun k l => if k = i ∧ l = j then 1 else 0

theorem sym_decomp (S : M4) (hS : Sᵀ = S) :
    S = S 0 0 • E 0 0 + S 1 1 • E 1 1 + S 2 2 • E 2 2 + S 3 3 • E 3 3 +
      S 0 1 • (E 0 1 + E 1 0) + S 0 2 • (E 0 2 + E 2 0) + S 0 3 • (E 0 3 + E 3 0) +
      S 1 2 • (E 1 2 + E 2 1) + S 1 3 • (E 1 3 + E 3 1) + S 2 3 • (E 2 3 + E 3 2) := by
  have h : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hS i) j
    simpa using this
  ext k l
  fin_cases k <;> fin_cases l <;> simp [E] <;> exact h _ _

theorem E_diag : ∀ i : Fin 4, E i i = vecMulVec (Pi.single i 1) (Pi.single i 1) := by
  decide +kernel

theorem E_off : ∀ i j : Fin 4, E i j + E j i = vecMulVec (Pi.single i 1 + Pi.single j 1)
    (Pi.single i 1 + Pi.single j 1) + vecMulVec (Pi.single i 1) (Pi.single i 1) +
      vecMulVec (Pi.single j 1) (Pi.single j 1) := by
  decide +kernel


theorem symp_blocks (A X C D : M4) :
    (fromBlocks A X C D)ᵀ * J * fromBlocks A X C D =
      fromBlocks (Cᵀ * A + Aᵀ * C) (Cᵀ * X + Aᵀ * D) (Dᵀ * A + Xᵀ * C) (Dᵀ * X + Xᵀ * D) := by
  simp [J, fromBlocks_transpose, fromBlocks_multiply]

theorem J_conj_blocks (A X C D : M4) :
    J * (fromBlocks A X C D)ᵀ * J = fromBlocks Dᵀ Xᵀ Cᵀ Aᵀ := by
  simp [J, fromBlocks_transpose, fromBlocks_multiply]

/-- A matrix maps `W` into itself exactly when its lower left block is zero. -/
theorem mapsTo_W_iff (M : Matrix ι ι 𝔽) : (∀ v ∈ W, M *ᵥ v ∈ W) ↔ M.toBlocks₂₁ = 0 := by
  constructor
  · intro h
    ext j k
    have hv : (Pi.single (Sum.inl k) 1 : ι → 𝔽) ∈ W := by
      intro j'
      simp
    have := h _ hv j
    simpa [mulVec, dotProduct, Pi.single_apply, toBlocks₂₁] using this
  · intro h v hv j
    have hv' : ∀ a, v (Sum.inr a) = 0 := hv
    have h' : ∀ k, M (Sum.inr j) (Sum.inl k) = 0 := fun k => by
      have := congrFun (congrFun h j) k
      simpa [toBlocks₂₁] using this
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, h', hv', zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]

/-- Preserving `ω` and mapping `W` into itself. -/
def IsP (M : Matrix ι ι 𝔽) : Prop := Mᵀ * J * M = J ∧ ∀ v ∈ W, M *ᵥ v ∈ W

theorem isP_iff_blocks (M : Matrix ι ι 𝔽) :
    IsP M ↔ M.toBlocks₂₁ = 0 ∧ M.toBlocks₁₁ᵀ * M.toBlocks₂₂ = 1 ∧
      M.toBlocks₂₂ᵀ * M.toBlocks₁₂ + M.toBlocks₁₂ᵀ * M.toBlocks₂₂ = 0 := by
  rw [IsP, mapsTo_W_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← fromBlocks_toBlocks M, symp_blocks, h2, J] at h1
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      fromBlocks_inj] at h1
    exact ⟨h2, h1.2.1, h1.2.2.2⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨?_, h2⟩
    rw [← fromBlocks_toBlocks M, symp_blocks, h2, J]
    have h5 : M.toBlocks₂₂ᵀ * M.toBlocks₁₁ = 1 := by
      have := congrArg transpose h3
      simpa [transpose_mul] using this
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h3, h4, h5]

theorem isP_inv_eq {M : GL ι 𝔽} (h : IsP M) : ((M⁻¹ : GL ι 𝔽) : Matrix ι ι 𝔽) = J * (M : Matrix ι ι 𝔽)ᵀ * J := by
  apply Units.inv_eq_of_mul_eq_one_left
  calc J * (M : Matrix ι ι 𝔽)ᵀ * J * M = J * ((M : Matrix ι ι 𝔽)ᵀ * J * M) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h.1, J_mul_J]

/-- **`P`**: the stabilizer of `W` in `Sp₈(𝔽₂)`. -/
def P : Subgroup (GL ι 𝔽) where
  carrier := {M | IsP M}
  one_mem' := ⟨by simp, fun v hv => by simpa using hv⟩
  mul_mem' := by
    rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [Units.val_mul, transpose_mul]
      calc (N : Matrix ι ι 𝔽)ᵀ * (M : Matrix ι ι 𝔽)ᵀ * J * (M * N)
          = (N : Matrix ι ι 𝔽)ᵀ * ((M : Matrix ι ι 𝔽)ᵀ * J * M) * N := by
            simp only [Matrix.mul_assoc]
        _ = J := by rw [hM1, hN1]
    · simp only [Units.val_mul]
      rw [← mulVec_mulVec]
      exact hM2 _ (hN2 v hv)
  inv_mem' := by
    intro M hM
    have hM' : IsP M := hM
    show IsP ((M⁻¹ : GL ι 𝔽) : Matrix ι ι 𝔽)
    rw [isP_inv_eq hM']
    rw [isP_iff_blocks] at hM' ⊢
    obtain ⟨h2, h3, h4⟩ := hM'
    rw [← fromBlocks_toBlocks (M : Matrix ι ι 𝔽), J_conj_blocks]
    simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₂, h2, transpose_zero, transpose_transpose, true_and]
    have h5 : M.1.toBlocks₂₂ * M.1.toBlocks₁₁ᵀ = 1 := mul_eq_one_comm.mp h3
    refine ⟨h5, ?_⟩
    -- with `A = M₁₁`, `X = M₁₂`, `D = M₂₂`: `Dᵀ X = Xᵀ D` and `A Dᵀ = 1` give `X Aᵀ = A Xᵀ`
    set A := M.1.toBlocks₁₁
    set X := M.1.toBlocks₁₂
    set Dm := M.1.toBlocks₂₂
    have hsym : Dmᵀ * X = Xᵀ * Dm := M4_add_eq_zero.mp h4
    have hAD : A * Dmᵀ = 1 := by
      have := congrArg transpose h5
      simpa [transpose_mul] using this
    have key : X * Aᵀ = A * Xᵀ := by
      calc X * Aᵀ = (A * Dmᵀ) * X * Aᵀ := by rw [hAD, Matrix.one_mul]
        _ = A * (Dmᵀ * X) * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = A * (Xᵀ * Dm) * Aᵀ := by rw [hsym]
        _ = A * Xᵀ * (Dm * Aᵀ) := by simp only [Matrix.mul_assoc]
        _ = A * Xᵀ := by rw [h5, Matrix.mul_one]
    rw [key]
    exact M4_add_self _

theorem mem_P {M : GL ι 𝔽} : M ∈ P ↔ IsP M := Iff.rfl

/-! ### `D(A)` and `R(S)` -/

/-- `D(A) = diag(A, A⁻ᵀ)`. -/
def D (A : GL (Fin 4) 𝔽) : GL ι 𝔽 :=
  ⟨fromBlocks A 0 0 ((A⁻¹ : GL (Fin 4) 𝔽) : M4)ᵀ, fromBlocks ((A⁻¹ : GL (Fin 4) 𝔽) : M4) 0 0 (A : M4)ᵀ,
    by
      rw [fromBlocks_multiply]
      simp [← transpose_mul],
    by
      rw [fromBlocks_multiply]
      simp [← transpose_mul]⟩

/-- `R(S) = [[1, S], [0, 1]]`, an involution over `𝔽₂`. -/
def R (S : M4) : GL ι 𝔽 :=
  ⟨fromBlocks 1 S 0 1, fromBlocks 1 S 0 1,
    by rw [fromBlocks_multiply]; simp [M4_add_self, fromBlocks_one],
    by rw [fromBlocks_multiply]; simp [M4_add_self, fromBlocks_one]⟩

theorem D_val (A : GL (Fin 4) 𝔽) :
    ((D A : GL ι 𝔽) : Matrix ι ι 𝔽) = fromBlocks A 0 0 ((A⁻¹ : GL (Fin 4) 𝔽) : M4)ᵀ := rfl

theorem R_val (S : M4) : ((R S : GL ι 𝔽) : Matrix ι ι 𝔽) = fromBlocks 1 S 0 1 := rfl

theorem R_add (S T : M4) : R (S + T) = R S * R T := by
  ext : 1
  simp [R_val, fromBlocks_multiply, add_comm]

theorem R_zero : R 0 = 1 := by
  ext : 1
  simp [R_val, fromBlocks_one]

theorem D_mul (A B : GL (Fin 4) 𝔽) : D (A * B) = D A * D B := by
  ext : 1
  simp [D_val, fromBlocks_multiply, _root_.mul_inv_rev, transpose_mul]

theorem D_mem (A : GL (Fin 4) 𝔽) : D A ∈ P := by
  rw [mem_P, isP_iff_blocks, D_val]
  simp [← transpose_mul]

theorem R_mem_iff (S : M4) : R S ∈ P ↔ Sᵀ = S := by
  rw [mem_P, isP_iff_blocks, R_val]
  simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₂, transpose_one, Matrix.one_mul, Matrix.mul_one, true_and]
  constructor
  · intro h
    exact (M4_add_eq_zero.mp h).symm
  · intro h
    rw [h, M4_add_self]

/-- `D(A) R(S) D(A)⁻¹ = R(A S Aᵀ)`. -/
theorem D_R_D (A : GL (Fin 4) 𝔽) (S : M4) : D A * R S * (D A)⁻¹ = R ((A : M4) * S * (A : M4)ᵀ) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext : 1
  simp [D_val, R_val, fromBlocks_multiply, Matrix.mul_assoc, ← transpose_mul]

/-! ### The order of `P` -/

/-- The symmetric matrix with diagonal `b 0, …, b 3` and upper entries `b 4, …, b 9`. -/
def symOf (b : Fin 10 → 𝔽) : M4 :=
  b 0 • E 0 0 + b 1 • E 1 1 + b 2 • E 2 2 + b 3 • E 3 3 +
    b 4 • (E 0 1 + E 1 0) + b 5 • (E 0 2 + E 2 0) + b 6 • (E 0 3 + E 3 0) +
    b 7 • (E 1 2 + E 2 1) + b 8 • (E 1 3 + E 3 1) + b 9 • (E 2 3 + E 3 2)

/-- The ten free entries of a symmetric matrix. -/
def entriesOf (S : M4) : Fin 10 → 𝔽 :=
  ![S 0 0, S 1 1, S 2 2, S 3 3, S 0 1, S 0 2, S 0 3, S 1 2, S 1 3, S 2 3]

theorem symOf_symm (b : Fin 10 → 𝔽) : (symOf b)ᵀ = symOf b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symOf, E]

theorem entriesOf_symOf (b : Fin 10 → 𝔽) : entriesOf (symOf b) = b := by
  ext k
  fin_cases k <;> simp [entriesOf, symOf, E]

theorem symOf_entriesOf {S : M4} (hS : Sᵀ = S) : symOf (entriesOf S) = S := by
  conv_rhs => rw [sym_decomp S hS]
  rfl

/-- There are `2¹⁰` symmetric `4 × 4` matrices over `𝔽₂`. -/
theorem card_symm : Nat.card {S : M4 // Sᵀ = S} = 2 ^ 10 := by
  let e : {S : M4 // Sᵀ = S} ≃ (Fin 10 → 𝔽) :=
    { toFun := fun S => entriesOf S.1
      invFun := fun b => ⟨symOf b, symOf_symm b⟩
      left_inv := fun S => Subtype.ext (symOf_entriesOf S.2)
      right_inv := fun b => entriesOf_symOf b }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-! ### The action on `W` -/

/-- The block `A` of an element of `P`, as an element of `GL₄(𝔽₂)`. -/
def blockA {M : GL ι 𝔽} (h : M ∈ P) : GL (Fin 4) 𝔽 :=
  ⟨M.1.toBlocks₁₁, M.1.toBlocks₂₂ᵀ,
    by
      have h3 := ((isP_iff_blocks _).mp h).2.1
      have := congrArg transpose (mul_eq_one_comm.mp h3)
      simpa [transpose_mul] using this,
    by
      have h3 := ((isP_iff_blocks _).mp h).2.1
      have := congrArg transpose h3
      simpa [transpose_mul] using this⟩

theorem blockA_val {M : GL ι 𝔽} (h : M ∈ P) : ((blockA h : GL (Fin 4) 𝔽) : M4) = M.1.toBlocks₁₁ := rfl

/-- **Structure of `P`**: `M = D(A) R(S)` with `A` the action on `W` and `S` symmetric. -/
theorem eq_D_mul_R {M : GL ι 𝔽} (h : M ∈ P) :
    M = D (blockA h) * R (M.1.toBlocks₂₂ᵀ * M.1.toBlocks₁₂) ∧
      (M.1.toBlocks₂₂ᵀ * M.1.toBlocks₁₂)ᵀ = M.1.toBlocks₂₂ᵀ * M.1.toBlocks₁₂ := by
  obtain ⟨h2, h3, h4⟩ := (isP_iff_blocks _).mp h
  have hinv : ((blockA h)⁻¹ : GL (Fin 4) 𝔽).1 = M.1.toBlocks₂₂ᵀ := rfl
  have hAD : M.1.toBlocks₁₁ * M.1.toBlocks₂₂ᵀ = 1 := (blockA h).mul_inv
  constructor
  · ext : 1
    rw [Units.val_mul, D_val, R_val, fromBlocks_multiply, hinv]
    conv_lhs => rw [← fromBlocks_toBlocks M.1]
    simp only [blockA_val, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      transpose_transpose, h2, ← Matrix.mul_assoc, hAD, Matrix.one_mul]
  · have : M.1.toBlocks₁₂ᵀ * M.1.toBlocks₂₂ = M.1.toBlocks₂₂ᵀ * M.1.toBlocks₁₂ :=
      (M4_add_eq_zero.mp h4).symm
    rw [transpose_mul, transpose_transpose, this]

/-- The action on `W` is a homomorphism on `P`. -/
def piW : P →* GL (Fin 4) 𝔽 where
  toFun M := blockA M.2
  map_one' := by
    ext : 1
    show toBlocks₁₁ (1 : Matrix ι ι 𝔽) = 1
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  map_mul' M N := by
    ext : 1
    have hN := ((isP_iff_blocks _).mp N.2).1
    show (M.1.1 * N.1.1).toBlocks₁₁ = M.1.1.toBlocks₁₁ * N.1.1.toBlocks₁₁
    conv_lhs => rw [← fromBlocks_toBlocks M.1.1, ← fromBlocks_toBlocks N.1.1, fromBlocks_multiply]
    simp [hN]

theorem piW_apply (M : P) : ((piW M : GL (Fin 4) 𝔽) : M4) = M.1.1.toBlocks₁₁ := rfl

theorem piW_D (A : GL (Fin 4) 𝔽) : piW ⟨D A, D_mem A⟩ = A := by
  ext : 1
  simp [piW_apply, D_val]

/-- `D(A) R(S)` has action `A` on `W` and shear `S`. -/
theorem blocks_D_mul_R (A : GL (Fin 4) 𝔽) (S : M4) :
    ((D A * R S : GL ι 𝔽) : Matrix ι ι 𝔽).toBlocks₁₁ = A ∧
      ((D A * R S : GL ι 𝔽) : Matrix ι ι 𝔽).toBlocks₂₂ᵀ *
        ((D A * R S : GL ι 𝔽) : Matrix ι ι 𝔽).toBlocks₁₂ = S := by
  rw [Units.val_mul, D_val, R_val, fromBlocks_multiply]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₂,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_transpose,
    true_and, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **The order of `P`** (the Proposition of the note): `|P| = 2¹⁰ · 20160 = 20 643 840`. -/
theorem card_P : Nat.card P = 20643840 := by
  let e : P ≃ GL (Fin 4) 𝔽 × {S : M4 // Sᵀ = S} :=
    { toFun := fun M => (blockA M.2, ⟨_, (eq_D_mul_R M.2).2⟩)
      invFun := fun p => ⟨D p.1 * R p.2.1, P.mul_mem (D_mem _) ((R_mem_iff _).mpr p.2.2)⟩
      left_inv := fun M => Subtype.ext (eq_D_mul_R M.2).1.symm
      right_inv := fun p => by
        obtain ⟨h1, h2⟩ := blocks_D_mul_R p.1 p.2.1
        refine Prod.ext ?_ (Subtype.ext ?_)
        · ext : 1
          exact h1
        · exact h2 }
  rw [Nat.card_congr e, Nat.card_prod, GL4.card_GL4, card_symm]
  norm_num

/-! ### Theorem 2, group step -/

/-- The Singer matrix `gS` moves `e₀` to every nonzero vector. -/
theorem singer_check : ∀ v : Fin 4 → 𝔽, v ≠ 0 → ∃ i < 15, v = (GL4.mS ^ i) *ᵥ Pi.single 0 1 := by
  decide +kernel

theorem gS_val : ((GL4.gS : GL (Fin 4) 𝔽) : M4) = GL4.mS := rfl

theorem exists_GL_map {w v : Fin 4 → 𝔽} (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ A : GL (Fin 4) 𝔽, (A : M4) *ᵥ w = v := by
  obtain ⟨i, -, hi⟩ := singer_check w hw
  obtain ⟨j, -, hj⟩ := singer_check v hv
  refine ⟨GL4.gS ^ j * (GL4.gS ^ i)⁻¹, ?_⟩
  have hgi : ((GL4.gS ^ i : GL (Fin 4) 𝔽) : M4) = GL4.mS ^ i := by rw [Units.val_pow_eq_pow_val]; rfl
  have hgj : ((GL4.gS ^ j : GL (Fin 4) 𝔽) : M4) = GL4.mS ^ j := by rw [Units.val_pow_eq_pow_val]; rfl
  rw [hi, hj, ← hgi, ← hgj]
  simp only [Units.val_mul, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem vecMulVec_mulVec (A : M4) (w : Fin 4 → 𝔽) :
    A * vecMulVec w w * Aᵀ = vecMulVec (A *ᵥ w) (A *ᵥ w) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- An additive subgroup containing the rank-one matrices `v vᵀ` contains every symmetric
matrix. -/
theorem symm_mem_of_rankOne (H : AddSubgroup M4)
    (hH : ∀ v : Fin 4 → 𝔽, vecMulVec v v ∈ H) {S : M4} (hS : Sᵀ = S) : S ∈ H := by
  have hd : ∀ i, E i i ∈ H := fun i => by rw [E_diag]; exact hH _
  have ho : ∀ i j, E i j + E j i ∈ H := fun i j => by
    rw [E_off]
    exact H.add_mem (H.add_mem (hH _) (hH _)) (hH _)
  have hs : ∀ (a : 𝔽) (M : M4), M ∈ H → a • M ∈ H := by
    intro a M hM
    have h01 : ∀ a : 𝔽, a = 0 ∨ a = 1 := by decide
    rcases h01 a with rfl | rfl
    · rw [zero_smul]; exact H.zero_mem
    · rw [one_smul]; exact hM
  rw [sym_decomp S hS]
  repeat' apply H.add_mem
  all_goals first
    | exact hs _ _ (hd _)
    | exact hs _ _ (ho _ _)

/-- **Theorem 2, group step.**  Let `F, F' ∈ P` act on `W` with orders `15` and `7`, and let
`F'⁷ = R(w wᵀ)` with `w ≠ 0`.  Then `F` and `F'` generate `P`. -/
theorem closure_eq_P {F F' : GL ι 𝔽} (hF : F ∈ P) (hF' : F' ∈ P)
    (h15 : orderOf (piW ⟨F, hF⟩) = 15) (h7 : orderOf (piW ⟨F', hF'⟩) = 7)
    {w : Fin 4 → 𝔽} (hw : w ≠ 0) (hR : F' ^ 7 = R (vecMulVec w w)) :
    Subgroup.closure {F, F'} = P := by
  set K := Subgroup.closure ({F, F'} : Set (GL ι 𝔽)) with hK
  have hKP : K ≤ P := by
    rw [hK, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hF
    · exact hF'
  -- the action on `W` generates `GL₄(𝔽₂)`
  have himg : (K.subgroupOf P).map piW = ⊤ := by
    apply GL4.eq_top_of_orders _ (x := piW ⟨F, hF⟩) (y := piW ⟨F', hF'⟩) _ _ h15 h7
    · exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr (Subgroup.subset_closure (by simp)))
    · exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr (Subgroup.subset_closure (by simp)))
  have hlift : ∀ A : GL (Fin 4) 𝔽, ∃ k ∈ K, ∃ hk : k ∈ P, piW ⟨k, hk⟩ = A := by
    intro A
    have : A ∈ (K.subgroupOf P).map piW := himg ▸ Subgroup.mem_top A
    obtain ⟨k, hk, e⟩ := Subgroup.mem_map.mp this
    exact ⟨k.1, Subgroup.mem_subgroupOf.mp hk, k.2, e⟩
  -- every `R(S)` with `S` symmetric lies in `K`
  have hRw : R (vecMulVec w w) ∈ K := by
    rw [← hR]
    exact K.pow_mem (Subgroup.subset_closure (by simp)) 7
  have hRv : ∀ v : Fin 4 → 𝔽, R (vecMulVec v v) ∈ K := by
    intro v
    by_cases hv : v = 0
    · rw [hv]
      have : (vecMulVec (0 : Fin 4 → 𝔽) (0 : Fin 4 → 𝔽) : M4) = 0 := by
        ext; simp [vecMulVec_apply]
      rw [this, R_zero]
      exact K.one_mem
    obtain ⟨A, hA⟩ := exists_GL_map hw hv
    obtain ⟨k, hkK, hkP, hkA⟩ := hlift A
    obtain ⟨hk, -⟩ := eq_D_mul_R hkP
    have hblock : blockA hkP = A := hkA
    rw [hblock] at hk
    set T := k.1.toBlocks₂₂ᵀ * k.1.toBlocks₁₂
    have hcomm : R T * R (vecMulVec w w) * (R T)⁻¹ = R (vecMulVec w w) := by
      rw [← R_add, add_comm, R_add, mul_assoc, mul_inv_cancel, mul_one]
    have hconj : k * R (vecMulVec w w) * k⁻¹ = R (vecMulVec v v) := by
      rw [hk, _root_.mul_inv_rev]
      calc D A * R T * R (vecMulVec w w) * ((R T)⁻¹ * (D A)⁻¹)
          = D A * (R T * R (vecMulVec w w) * (R T)⁻¹) * (D A)⁻¹ := by group
        _ = D A * R (vecMulVec w w) * (D A)⁻¹ := by rw [hcomm]
        _ = R (vecMulVec v v) := by rw [D_R_D, vecMulVec_mulVec, hA]
    rw [← hconj]
    exact K.mul_mem (K.mul_mem hkK hRw) (K.inv_mem hkK)
  have hRS : ∀ S : M4, Sᵀ = S → R S ∈ K := by
    intro S hS
    let H : AddSubgroup M4 :=
      { carrier := {S | R S ∈ K}
        add_mem' := fun {a b} ha hb => by
          show R (a + b) ∈ K
          rw [R_add]
          exact K.mul_mem ha hb
        zero_mem' := by
          show R 0 ∈ K
          rw [R_zero]
          exact K.one_mem
        neg_mem' := fun {a} ha => by
          show R (-a) ∈ K
          rw [M4_neg]
          exact ha }
    exact symm_mem_of_rankOne H hRv hS
  -- conclusion
  refine le_antisymm hKP fun M hM => ?_
  obtain ⟨k, hkK, hkP, hkA⟩ := hlift (blockA hM)
  obtain ⟨hk, hkS⟩ := eq_D_mul_R hkP
  obtain ⟨hMe, hMS⟩ := eq_D_mul_R hM
  have hblock : blockA hkP = blockA hM := hkA
  rw [hblock] at hk
  set T := k.1.toBlocks₂₂ᵀ * k.1.toBlocks₁₂ with hT
  set SM := M.1.toBlocks₂₂ᵀ * M.1.toBlocks₁₂ with hSM
  have hMk : M = k * R (T + SM) := by
    calc M = D (blockA hM) * R SM := hMe
      _ = D (blockA hM) * R T * R (T + SM) := by
          rw [mul_assoc, ← R_add, ← add_assoc, M4_add_self, zero_add]
      _ = k * R (T + SM) := by rw [← hk]
  rw [hMk]
  refine K.mul_mem hkK (hRS _ ?_)
  rw [transpose_add, hkS, hMS]

/-! ### The two representatives of the note -/

/-- `B` of the note: it fixes `e₁` and has order `7`. -/
def mB : M4 := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 1; 0, 0, 1, 0]

def mBinv : M4 := mB ^ 6

def gB : GL (Fin 4) 𝔽 := ⟨mB, mBinv, by decide +kernel, by decide +kernel⟩

/-- `g = D(A)`, `A` the companion matrix of `t⁴ + t + 1`. -/
def g : GL ι 𝔽 := D GL4.gS

/-- `h = D(B) R(E₁₁)`. -/
def h : GL ι 𝔽 := D gB * R (vecMulVec (Pi.single 0 1) (Pi.single 0 1))

theorem g_mem : g ∈ P := D_mem _

theorem h_mem : h ∈ P :=
  P.mul_mem (D_mem _) ((R_mem_iff _).mpr (by ext i j; simp [vecMulVec_apply, mul_comm]))

theorem orderOf_mat {n : ℕ} {A : GL (Fin 4) 𝔽} (h1 : (A : M4) ^ n = 1)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ n → (A : M4) ^ (n / p) ≠ 1) : orderOf A = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · ext : 1
    rw [Units.val_pow_eq_pow_val, h1, Units.val_one]
  · intro p hp hpn h
    apply h2 p hp hpn
    have := congrArg Units.val h
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at this

theorem orderOf_piW_g : orderOf (piW ⟨g, g_mem⟩) = 15 := by
  rw [show piW ⟨g, g_mem⟩ = GL4.gS from piW_D _]
  apply orderOf_mat (by rw [gS_val]; decide +kernel)
  intro p hp hpn
  rw [gS_val]
  have hp15 : p ≤ 15 := Nat.le_of_dvd (by norm_num) hpn
  interval_cases p <;> first | (exfalso; norm_num at hp; done) | (exfalso; norm_num at hpn; done) | decide +kernel

theorem piW_h : piW ⟨h, h_mem⟩ = gB := by
  ext : 1
  simp [piW_apply, h, D_val, R_val, fromBlocks_multiply, gB]

theorem orderOf_piW_h : orderOf (piW ⟨h, h_mem⟩) = 7 := by
  rw [piW_h]
  apply orderOf_mat (by show mB ^ 7 = 1; decide +kernel)
  intro p hp hpn
  have hp7 : p = 7 := ((Nat.prime_def.mp (by norm_num : Nat.Prime 7)).2 p hpn).resolve_left hp.one_lt.ne'
  subst hp7
  show mB ^ 1 ≠ 1
  decide +kernel

theorem h_pow_7 : h ^ 7 = R (vecMulVec (Pi.single 0 1) (Pi.single 0 1)) := by
  ext : 1
  rw [Units.val_pow_eq_pow_val]
  show (((D gB : GL ι 𝔽) : Matrix ι ι 𝔽) * fromBlocks 1 _ 0 1) ^ 7 = fromBlocks 1 _ 0 1
  rw [D_val]
  have hBinv : ((gB⁻¹ : GL (Fin 4) 𝔽) : M4) = mBinv := rfl
  rw [hBinv]
  decide +kernel

/-- **The two representatives generate `P`.** -/
theorem closure_g_h : Subgroup.closure {g, h} = P :=
  closure_eq_P g_mem h_mem orderOf_piW_g orderOf_piW_h
    (w := Pi.single 0 1) (by decide) h_pow_7

end Mathieu.Sp
