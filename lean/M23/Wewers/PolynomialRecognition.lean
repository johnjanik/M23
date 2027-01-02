import M23.Wewers.PolynomialAction

/-! Recognition before the base change. Transitivity follows from the
linear occurrence of the independent target coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial M23.Kit

variable (i : Tail) (K : Type) [Field K]

theorem polyIrreducible : Irreducible (i.polynomial K) := by
  obtain ⟨hm,d⟩ := i.prod_monic K
  have sw := (MulEquiv.irreducible_iff (Bivariate.swap (R := K))).mpr
    (irreducible_X_sub_C (i.prodQ K))
  rw [_root_.map_sub,Bivariate.swap_Y,Bivariate.swap_C] at sw
  have hi : Irreducible ((i.prodQ K).map C - C X) :=
    Associated.irreducible ⟨-1,by simp [neg_sub]⟩ sw
  have hh : ((i.prodQ K).map C - C X).Monic := by
    refine (hm.map C).sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree (hm.map C).ne_zero,hm.natDegree_map,d]
    norm_num
  have h := (hh.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hi
  rw [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,RatFunc.algebraMap_X] at h
  exact h

theorem polyTransitive (e : i.PolySheets K ≃ Fin 23) :
    ∀ x : Fin 23, ∃ σ ∈ (i.polyPermutation K e).range, σ 0 = x := by
  intro x
  have h := i.polyIrreducible K
  have h0 := minpoly.eq_of_irreducible h (mem_rootSet.mp (e.symm 0).property).2
  have hx := minpoly.eq_of_irreducible h (mem_rootSet.mp (e.symm x).property).2
  obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (i.polynomial K).SplittingField).mp
    (hx.symm.trans h0)
  have eq : g • e.symm 0 = e.symm x := Subtype.ext hg
  refine ⟨_,⟨g,rfl⟩,?_⟩
  have ht := (i.polyPermutation_apply K e g (e.symm 0)).trans (congrArg e eq)
  simpa only [e.apply_symm_apply] using ht

theorem polyRecognized
    (pres : ∃ e : i.PolySheets K ≃ Fin 23, ∀ g, respectsFive (i.polyPermutation K e g))
    (order : ∃ g : (i.polynomial K).Gal, g^253 ≠ 1) : i.Recognized K := by
  obtain ⟨e,he⟩ := pres
  obtain ⟨g,hg⟩ := order
  refine ⟨e,monodromy ?_ (i.polyTransitive K e)
    (show i.polyPermutation K e g ∈ (i.polyPermutation K e).range from ⟨g,rfl⟩) ?_⟩
  · rintro _ ⟨σ,rfl⟩
    exact he σ
  · rwa [← map_pow, ← (i.polyPermutation K e).map_one, (i.polyPermutation_injective K e).ne_iff]

theorem polySeparable [CharP K 23] : (i.polynomial K).Separable := by
  have h := (separable_iff_derivative_ne_zero (i.generic_irreducible K)).mp (i.generic_separable K)
  apply (separable_iff_derivative_ne_zero (i.polyIrreducible K)).mpr
  simpa only [polynomial, eliminant, derivative_sub, derivative_C] using h

end Mathieu.LocalTails.Tail
