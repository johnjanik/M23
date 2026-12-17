/-
Heptad sums and duad sums are distinct [GM, Lemma 5.4].

Let `K` be a field of characteristic `0` and `α₀, …, α₂₂ ∈ K` distinct, labelled so that every
element of `M₂₃` is induced by a field automorphism: `σ (αᵢ) = α_{g i}`.  This is the situation
of a polynomial over `ℚ` whose Galois group acts on its roots as `M₂₃`, with `K` its splitting
field.  Then the `253` sums `∑_{i ∈ H} αᵢ` over the heptads are pairwise distinct, and so are
the `253` sums over the duads (`heptad_sums_ne`, `duad_sums_ne`).

Proof.  The rational relations `∑ vᵢ αᵢ = 0` with `∑ vᵢ = 0` form a subspace stable under
`M₂₃`.  A nonzero one generates the whole augmentation module, because `M₂₃` is `2`-transitive:
for `u` with `∑ uᵢ = 0`,

  `∑_{g ∈ M₂₃} ⟨g v, u⟩ g v = (|M₂₃| ‖v‖² / 22) u`,

since the matrix `∑_g (g v)(g v)ᵀ` commutes with `M₂₃`, so is constant on the diagonal and off
it, has trace `|M₂₃| ‖v‖²` and entry sum `0` (`sum_smul_eq`).  So `αₐ - α_b` would be a relation
for all `a`, `b`, against the distinctness of the roots (`relation_eq_zero`).
-/
import M23.FourTransitive
import M23.Steiner
import Mathlib.FieldTheory.PolynomialGaloisGroup

namespace Mathieu

open M23.Kit

/-! ### Averaging over a `2`-transitive group -/

section Average

open Classical

/-- `g v`, the vector `j ↦ v (g⁻¹ j)`. -/
def act (g : P23) (v : Fin 23 → ℚ) : Fin 23 → ℚ := fun j => v (g⁻¹ j)

theorem two_transitive {i j k l : Fin 23} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ g ∈ M23, g i = k ∧ g j = l := by
  have := fourTransitive
  have : MulAction.IsMultiplyPretransitive M23 (Fin 23) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := 4) (by norm_num) (by simp)
  let x : Fin 2 ↪ Fin 23 := ⟨![i, j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  let y : Fin 2 ↪ Fin 23 := ⟨![k, l], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  obtain ⟨g, hg⟩ := MulAction.isMultiplyPretransitive_iff.mp this x y
  exact ⟨g, g.2, congrArg (fun e : Fin 2 ↪ Fin 23 => e 0) hg,
    congrArg (fun e : Fin 2 ↪ Fin 23 => e 1) hg⟩

variable (v : Fin 23 → ℚ)

/-- The averaged matrix `∑_g (g v)(g v)ᵀ`. -/
noncomputable def avg (i j : Fin 23) : ℚ := ∑ g : M23, act g v i * act g v j

theorem avg_conj {h : P23} (hh : h ∈ M23) (i j : Fin 23) : avg v (h i) (h j) = avg v i j := by
  unfold avg
  let e : M23 ≃ M23 := Equiv.mulLeft ⟨h, hh⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [act, e, Equiv.Perm.mul_apply, _root_.mul_inv_rev]

theorem avg_diag (i : Fin 23) : avg v i i = avg v 0 0 := by
  obtain ⟨g, hg, hgi, -⟩ := two_transitive (i := 0) (j := 1) (k := i) (l := if i = 0 then 1 else 0)
    (by decide) (by split_ifs with h <;> simp [h])
  rw [← hgi, avg_conj v hg]

theorem avg_off {i j : Fin 23} (hij : i ≠ j) : avg v i j = avg v 0 1 := by
  obtain ⟨g, hg, hgi, hgj⟩ := two_transitive (i := 0) (j := 1) (by decide) hij
  rw [← hgi, ← hgj, avg_conj v hg]

theorem sum_act (g : P23) (w : Fin 23 → ℚ) : ∑ j, act g w j = ∑ j, w j := by
  unfold act
  exact Equiv.sum_comp g⁻¹ w

theorem sum_act_sq (g : P23) (w : Fin 23 → ℚ) : ∑ j, act g w j * act g w j = ∑ j, w j * w j := by
  unfold act
  exact Equiv.sum_comp g⁻¹ (fun k => w k * w k)

theorem trace_avg : ∑ i, avg v i i = Fintype.card M23 * ∑ k, v k * v k := by
  unfold avg
  rw [Finset.sum_comm]
  simp only [sum_act_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem total_avg (hv : ∑ i, v i = 0) : ∑ i, ∑ j, avg v i j = 0 := by
  have h0 : ∀ g : M23, ∑ i, ∑ j, act g v i * act g v j = 0 := by
    intro g
    simp only [← Finset.mul_sum, sum_act, hv, mul_zero, Finset.sum_const_zero]
  have e : ∑ i, ∑ j, avg v i j = ∑ g : M23, ∑ i, ∑ j, act g v i * act g v j := by
    unfold avg
    calc ∑ i, ∑ j, ∑ g : M23, act g v i * act g v j
        = ∑ i, ∑ g : M23, ∑ j, act g v i * act g v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ g : M23, ∑ i, ∑ j, act g v i * act g v j := Finset.sum_comm
  rw [e]
  exact Finset.sum_eq_zero fun g _ => h0 g

/-- The constant `|M₂₃| ‖v‖² / 22`. -/
noncomputable def scale : ℚ := Fintype.card M23 * (∑ k, v k * v k) / 22

theorem scale_ne_zero (hv0 : v ≠ 0) : scale v ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv0
  have hpos : 0 < ∑ k, v k * v k :=
    lt_of_lt_of_le (mul_self_pos.mpr hk)
      (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ k))
  have : (0 : ℚ) < Fintype.card M23 := by exact_mod_cast Fintype.card_pos
  unfold scale
  positivity

/-- **Averaging.**  For `∑ vᵢ = 0` and `∑ uᵢ = 0`, `∑_g ⟨g v, u⟩ g v = (|M₂₃| ‖v‖² / 22) u`. -/
theorem sum_smul_eq (hv : ∑ i, v i = 0) (u : Fin 23 → ℚ) (hu : ∑ i, u i = 0) (i : Fin 23) :
    ∑ g : M23, (∑ j, act g v j * u j) * act g v i = scale v * u i := by
  set a := avg v 0 0
  set b := avg v 0 1
  have h1 : ∑ g : M23, (∑ j, act g v j * u j) * act g v i = ∑ j, avg v i j * u j := by
    unfold avg
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  have hrow : ∑ j, avg v i j * u j = a * u i + b * (∑ j, u j - u i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), avg_diag]
    have h2 : ∑ j ∈ Finset.univ.erase i, avg v i j * u j = b * ∑ j ∈ Finset.univ.erase i, u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [avg_off v (Finset.ne_of_mem_erase hj).symm]
    have h3 : ∑ j ∈ Finset.univ.erase i, u j = ∑ j, u j - u i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [h2, h3]
  have htr : 23 * a = Fintype.card M23 * ∑ k, v k * v k := by
    rw [← trace_avg]
    simp only [avg_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have htot : 23 * a + 506 * b = 0 := by
    have h := total_avg v hv
    have hrow' : ∀ i, ∑ j, avg v i j = a + 22 * b := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), avg_diag]
      have : ∑ j ∈ Finset.univ.erase i, avg v i j = ∑ j ∈ Finset.univ.erase i, b :=
        Finset.sum_congr rfl fun j hj => avg_off v (Finset.ne_of_mem_erase hj).symm
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp only [hrow', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    linarith
  rw [h1, hrow, hu]
  have hb : b = -a / 22 := by linarith
  have ha : a = (Fintype.card M23 * ∑ k, v k * v k) / 23 := by linarith
  rw [hb, ha, scale]
  ring

end Average

/-! ### Rational relations among the roots -/

variable {K : Type*} [Field K] [CharZero K]

/-- Every element of `M₂₃` is induced by a field automorphism: `σ (αᵢ) = α_{g i}`. -/
def RealizesM23 (α : Fin 23 → K) : Prop :=
  ∀ g ∈ M23, ∃ σ : K ≃+* K, ∀ i, σ (α i) = α (g i)

omit [CharZero K] in
/-- The hypothesis holds when every element of `M₂₃` is induced by an automorphism of `K` over a
subfield `F`: for instance by the Galois group `f.Gal` of a polynomial `f` over `ℚ`, acting on
its roots in the splitting field. -/
theorem RealizesM23.of_algEquiv {F : Type*} [Field F] [Algebra F K] {α : Fin 23 → K}
    (h : ∀ g ∈ M23, ∃ σ : K ≃ₐ[F] K, ∀ i, σ (α i) = α (g i)) : RealizesM23 α := by
  intro g hg
  obtain ⟨σ, hσ⟩ := h g hg
  exact ⟨σ.toRingEquiv, hσ⟩

theorem relation_act {α : Fin 23 → K} (hG : RealizesM23 α) {v : Fin 23 → ℚ}
    (hrel : ∑ i, (v i : K) * α i = 0) {g : P23} (hg : g ∈ M23) :
    ∑ j, (act g v j : K) * α j = 0 := by
  obtain ⟨σ, hσ⟩ := hG g hg
  have h := congrArg σ hrel
  rw [map_sum, map_zero] at h
  simp only [map_mul, map_ratCast, hσ] at h
  rw [← h, ← Equiv.sum_comp g]
  simp [act]

/-- **A rational relation `∑ vᵢ αᵢ = 0` with `∑ vᵢ = 0` among distinct roots is trivial.** -/
theorem relation_eq_zero {α : Fin 23 → K} (hα : Function.Injective α) (hG : RealizesM23 α)
    {v : Fin 23 → ℚ} (hv : ∑ i, v i = 0) (hrel : ∑ i, (v i : K) * α i = 0) : v = 0 := by
  classical
  by_contra hne
  -- `α₀ - α₁` is a relation
  let u : Fin 23 → ℚ := fun j => (if j = 0 then 1 else 0) - (if j = 1 then 1 else 0)
  have hu : ∑ i, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hdiff : ∑ j, (u j : K) * α j = α 0 - α 1 := by
    simp only [u, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (fun q : ℚ => (q : K)),
      Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h2 : (scale v : K) * ∑ j, (u j : K) * α j = 0 := by
    have e : ∀ j, (scale v : K) * ((u j : K) * α j) =
        ∑ g : M23, ((∑ l, act g v l * u l : ℚ) : K) * ((act g v j : K) * α j) := by
      intro j
      rw [← mul_assoc, ← Rat.cast_mul, ← sum_smul_eq v hv u hu j, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Rat.cast_mul]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← Finset.mul_sum, relation_act hG hrel g.2, mul_zero]
  have hsum := (mul_eq_zero.mp h2).resolve_left (Rat.cast_ne_zero.mpr (scale_ne_zero v hne))
  rw [hdiff, sub_eq_zero] at hsum
  exact absurd (hα hsum) (by decide)

/-! ### Heptad sums and duad sums -/

theorem sum_ind (r : Finset (Fin 23)) : ∑ i, (if i ∈ r then (1 : ℚ) else 0) = r.card := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [CharZero K] in
theorem sum_ind_mul (r : Finset (Fin 23)) (α : Fin 23 → K) :
    ∑ i, ((if i ∈ r then (1 : ℚ) else 0 : ℚ) : K) * α i = ∑ i ∈ r, α i := by
  simp only [apply_ite (fun q : ℚ => (q : K)), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Two sums over distinct sets of the same size differ. -/
theorem sums_ne {α : Fin 23 → K} (hα : Function.Injective α) (hG : RealizesM23 α)
    {s t : Finset (Fin 23)} (hst : s.card = t.card) (hne : s ≠ t) :
    ∑ i ∈ s, α i ≠ ∑ i ∈ t, α i := by
  classical
  intro h
  let v : Fin 23 → ℚ := fun i => (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  have hv : ∑ i, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, sum_ind, hst, sub_self]
  have hrel : ∑ i, (v i : K) * α i = 0 := by
    simp only [v, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_ind_mul, h, sub_self]
  have h0 := relation_eq_zero hα hG hv hrel
  apply hne
  ext i
  have := congrFun h0 i
  simp only [v, Pi.zero_apply] at this
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

/-- **Heptad sums are distinct [GM, Lemma 5.4].** -/
theorem heptad_sums_ne {α : Fin 23 → K} (hα : Function.Injective α) (hG : RealizesM23 α)
    {H H' : Finset (Fin 23)} (hH : IsHeptad H) (hH' : IsHeptad H') (hne : H ≠ H') :
    ∑ i ∈ H, α i ≠ ∑ i ∈ H', α i :=
  sums_ne hα hG (by rw [hH.card, hH'.card]) hne

/-- **Duad sums are distinct [GM, Lemma 5.4].** -/
theorem duad_sums_ne {α : Fin 23 → K} (hα : Function.Injective α) (hG : RealizesM23 α)
    {D D' : Finset (Fin 23)} (hD : D.card = 2) (hD' : D'.card = 2) (hne : D ≠ D') :
    ∑ i ∈ D, α i ≠ ∑ i ∈ D', α i :=
  sums_ne hα hG (by rw [hD, hD']) hne

/-- **Lemma 5.4 for a polynomial over `ℚ`**: if the roots `α₀, …, α₂₂` of `f` in its splitting
field are labelled so that every element of `M₂₃` comes from the Galois group, the heptad sums
are distinct, and so are the duad sums. -/
theorem heptad_sums_ne_of_gal {f : Polynomial ℚ} {α : Fin 23 → f.SplittingField}
    (hα : Function.Injective α) (h : ∀ g ∈ M23, ∃ σ : f.Gal, ∀ i, σ (α i) = α (g i))
    {H H' : Finset (Fin 23)} (hH : IsHeptad H) (hH' : IsHeptad H') (hne : H ≠ H') :
    ∑ i ∈ H, α i ≠ ∑ i ∈ H', α i :=
  heptad_sums_ne hα (RealizesM23.of_algEquiv h) hH hH' hne

theorem duad_sums_ne_of_gal {f : Polynomial ℚ} {α : Fin 23 → f.SplittingField}
    (hα : Function.Injective α) (h : ∀ g ∈ M23, ∃ σ : f.Gal, ∀ i, σ (α i) = α (g i))
    {D D' : Finset (Fin 23)} (hD : D.card = 2) (hD' : D'.card = 2) (hne : D ≠ D') :
    ∑ i ∈ D, α i ≠ ∑ i ∈ D', α i :=
  duad_sums_ne hα (RealizesM23.of_algEquiv h) hD hD' hne

end Mathieu
