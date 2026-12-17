/-
The invariants `J₅` and `J₇` [GM, Proposition 8.1 (i)].

`J₅` is the sum of the squarefree monomials `∏_{i ∈ T} xᵢ` over the five-subsets `T` of the
points that lie in a heptad, and `J₇` the same sum over the heptads.  A permutation that maps
five-subsets of heptads to five-subsets of heptads preserves the Steiner system, because a
seven-set all of whose five-subsets lie in heptads is a heptad: it lies in the heptad through any
four of its points.  So the stabilizer of `J₅` in `Sym(23)` is `M₂₃`, and so is that of `J₇`
(`rename_J5_iff`, `rename_J7_iff`).
-/
import Mathlib.Algebra.MvPolynomial.Rename
import M23.AutSteiner

namespace Mathieu

open M23.Kit MvPolynomial

/-! ### Sums of squarefree monomials -/

/-- The exponent vector of the squarefree monomial `∏_{i ∈ U} xᵢ`. -/
noncomputable def expo (U : Finset (Fin 23)) : Fin 23 →₀ ℕ := ∑ i ∈ U, Finsupp.single i 1

theorem expo_apply (U : Finset (Fin 23)) (i : Fin 23) : expo U i = if i ∈ U then 1 else 0 := by
  simp [expo, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem expo_injective : Function.Injective expo := by
  intro U V h
  ext i
  have := congrArg (fun e => e i) h
  simp only [expo_apply] at this
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp_all

theorem prod_X_eq (U : Finset (Fin 23)) :
    ∏ i ∈ U, (X i : MvPolynomial (Fin 23) ℚ) = monomial (expo U) 1 := by
  rw [expo, monomial_sum_one]
  rfl

/-- The sum of the squarefree monomials `∏_{i ∈ U} xᵢ` over a family of sets of points. -/
noncomputable def sumProd (F : Finset (Finset (Fin 23))) : MvPolynomial (Fin 23) ℚ :=
  ∑ U ∈ F, ∏ i ∈ U, X i

theorem coeff_sumProd (F : Finset (Finset (Fin 23))) (U : Finset (Fin 23)) :
    (sumProd F).coeff (expo U) = if U ∈ F then 1 else 0 := by
  simp only [sumProd, prod_X_eq, coeff_sum, coeff_monomial, expo_injective.eq_iff]
  exact Finset.sum_ite_eq' F U (fun _ => (1 : ℚ))

theorem sumProd_injective : Function.Injective sumProd := by
  intro F G h
  ext U
  have := congrArg (fun p : MvPolynomial (Fin 23) ℚ => p.coeff (expo U)) h
  simp only [coeff_sumProd] at this
  by_cases hF : U ∈ F <;> by_cases hG : U ∈ G <;> simp_all

theorem rename_sumProd (σ : P23) (F : Finset (Finset (Fin 23))) :
    rename σ (sumProd F) = sumProd (F.image (·.image σ)) := by
  simp only [sumProd, map_sum, map_prod, rename_X]
  rw [Finset.sum_image (fun U _ V _ h => Finset.image_injective σ.injective h)]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_image (fun i _ j _ h => σ.injective h)]

/-- A permutation fixes `sumProd F` exactly when it permutes `F`. -/
theorem rename_sumProd_iff (σ : P23) (F : Finset (Finset (Fin 23))) :
    rename σ (sumProd F) = sumProd F ↔ F.image (·.image σ) = F := by
  rw [rename_sumProd]
  exact ⟨fun h => sumProd_injective h, fun h => by rw [h]⟩

/-- A family that a permutation maps into itself is mapped onto itself. -/
theorem image_eq_of_maps {σ : P23} {F : Finset (Finset (Fin 23))}
    (h : ∀ U ∈ F, U.image σ ∈ F) : F.image (·.image σ) = F := by
  apply Finset.eq_of_subset_of_card_le
  · intro V hV
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
    exact h U hU
  · rw [Finset.card_image_of_injective _ (Finset.image_injective σ.injective)]

/-! ### Heptads and their five-subsets -/

/-- A set of points contained in a heptad. -/
def InHeptad (T : Finset (Fin 23)) : Prop := ∃ h, IsHeptad h ∧ T ⊆ h

open Classical in
/-- The heptads, as a finite set. -/
noncomputable def heptadSet : Finset (Finset (Fin 23)) :=
  (Finset.univ.powersetCard 7).filter IsHeptad

open Classical in
/-- The five-subsets contained in a heptad. -/
noncomputable def fiveSet : Finset (Finset (Fin 23)) :=
  (Finset.univ.powersetCard 5).filter InHeptad

theorem mem_heptadSet {H : Finset (Fin 23)} : H ∈ heptadSet ↔ IsHeptad H := by
  classical
  simp only [heptadSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h.card, h⟩⟩

theorem mem_fiveSet {T : Finset (Fin 23)} : T ∈ fiveSet ↔ T.card = 5 ∧ InHeptad T := by
  classical
  simp [fiveSet, Finset.mem_filter, Finset.mem_powersetCard]

/-- `J₅`: the sum of the squarefree monomials over the five-subsets of heptads. -/
noncomputable def J5 : MvPolynomial (Fin 23) ℚ := sumProd fiveSet

/-- `J₇`: the sum of the squarefree monomials over the heptads. -/
noncomputable def J7 : MvPolynomial (Fin 23) ℚ := sumProd heptadSet

theorem InHeptad.image {T : Finset (Fin 23)} (h : InHeptad T) {σ : P23} (hσ : σ ∈ M23) :
    InHeptad (T.image σ) := by
  obtain ⟨H, hH, hT⟩ := h
  exact ⟨H.image σ, hH.image hσ, Finset.image_subset_image hT⟩

/-- **A seven-set all of whose five-subsets lie in heptads is a heptad.** -/
theorem isHeptad_of_fives {K : Finset (Fin 23)} (hK : K.card = 7)
    (h5 : ∀ T ⊆ K, T.card = 5 → InHeptad T) : IsHeptad K := by
  obtain ⟨T₀, hT₀K, hT₀⟩ := Finset.exists_subset_card_eq (show 4 ≤ K.card by omega)
  obtain ⟨H₀, ⟨hH₀, hT₀H₀⟩, huniq⟩ := steiner T₀ hT₀
  have hsub : K ⊆ H₀ := by
    intro i hi
    by_cases hiT : i ∈ T₀
    · exact hT₀H₀ hiT
    · have hc : (insert i T₀).card = 5 := by rw [Finset.card_insert_of_notMem hiT, hT₀]
      obtain ⟨H, hH, hsubH⟩ := h5 (insert i T₀) (Finset.insert_subset hi hT₀K) hc
      have hHeq : H = H₀ := huniq H ⟨hH, (Finset.subset_insert i T₀).trans hsubH⟩
      exact hHeq ▸ hsubH (Finset.mem_insert_self i T₀)
  have hKH : K = H₀ := Finset.eq_of_subset_of_card_le hsub (by rw [hH₀.card, hK])
  exact hKH ▸ hH₀

/-- **[GM, Proposition 8.1 (i)].**  A permutation that maps the five-subsets of heptads to
five-subsets of heptads preserves the Steiner system, so it lies in `M₂₃`. -/
theorem mem_M23_of_fives {σ : P23}
    (h : ∀ T : Finset (Fin 23), T.card = 5 → InHeptad T → InHeptad (T.image σ)) : σ ∈ M23 := by
  classical
  apply mem_M23_of_pres
  intro H hH
  apply isHeptad_of_fives
  · rw [Finset.card_image_of_injective _ σ.injective, hH.card]
  · intro T hT h5
    have hT' : T = (T.image (σ⁻¹ : P23)).image σ := by
      rw [Finset.image_image]
      simp
    have hsub : T.image (σ⁻¹ : P23) ⊆ H := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hT hj)
      simpa using hk
    have hcard : (T.image (σ⁻¹ : P23)).card = 5 := by
      rw [Finset.card_image_of_injective _ (σ⁻¹ : P23).injective, h5]
    rw [hT']
    exact h _ hcard ⟨H, hH, hsub⟩

/-! ### The stabilizers of `J₇` and `J₅` -/

/-- **The stabilizer of `J₇` in `Sym(23)` is `M₂₃`** [GM, Proposition 8.1 (i)]. -/
theorem rename_J7_iff (σ : P23) : rename σ J7 = J7 ↔ σ ∈ M23 := by
  rw [J7, rename_sumProd_iff]
  constructor
  · intro h
    apply mem_M23_of_pres
    intro H hH
    have : H.image σ ∈ heptadSet.image (·.image σ) :=
      Finset.mem_image_of_mem (·.image σ) (mem_heptadSet.mpr hH)
    rw [h] at this
    exact mem_heptadSet.mp this
  · intro hσ
    exact image_eq_of_maps fun H hH => mem_heptadSet.mpr ((mem_heptadSet.mp hH).image hσ)

/-- **The stabilizer of `J₅` in `Sym(23)` is `M₂₃`** [GM, Proposition 8.1 (i)]. -/
theorem rename_J5_iff (σ : P23) : rename σ J5 = J5 ↔ σ ∈ M23 := by
  rw [J5, rename_sumProd_iff]
  constructor
  · intro h
    apply mem_M23_of_fives
    intro T hT hin
    have : T.image σ ∈ fiveSet.image (·.image σ) :=
      Finset.mem_image_of_mem (·.image σ) (mem_fiveSet.mpr ⟨hT, hin⟩)
    rw [h] at this
    exact (mem_fiveSet.mp this).2
  · intro hσ
    refine image_eq_of_maps fun T hT => ?_
    obtain ⟨h5, hin⟩ := mem_fiveSet.mp hT
    exact mem_fiveSet.mpr ⟨by rw [Finset.card_image_of_injective _ σ.injective, h5],
      hin.image hσ⟩

end Mathieu
