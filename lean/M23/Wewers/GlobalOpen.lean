import M23.Wewers.GlobalCompare
import M23.Wewers.IntegralNodeGlue

/-! Normalized functions on an open are computed inside the one
generic field. Clearing denominators proves the restriction formula.
The gluing equivalence acts by the identity on rational functions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open IntegralNode
variable {A D E : Type} [CommRing A] [CommRing D] [Field E]

theorem restrict_iff (M : Submonoid A) [Algebra A D] [IsLocalization M D]
    (f : A →+* E) (g : D →+* E) (eq : ∀ a, g (algebraMap A D a) = f a) (z : E) :
    g.IsIntegralElem z ↔ ∃ a : M, f.IsIntegralElem (f a * z) := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq fun a => (eq a).symm
  constructor
  · exact IsIntegral.exists_multiple_integral_of_isLocalization M z (Rₘ := D)
  · rintro ⟨a,h⟩
    have hi : IsIntegral A (f a * z) := h
    obtain ⟨b,hb⟩ := (IsLocalization.map_units D a).exists_left_inv
    have inv : g b * f a = 1 := by rw [← eq,← map_mul,hb,map_one]
    have H := (isIntegral_algebraMap (A := E) (x := b)).mul (hi.tower_top (A := D))
    change IsIntegral D (g b * (f a * z)) at H
    rwa [← mul_assoc,inv,one_mul] at H

def Away (f : A →+* E) (x : A) (z : E) : Prop :=
  ∃ n : ℕ, f.IsIntegralElem (f x ^ n * z)

theorem away_iff (f : A →+* E) (x : A) (g : Localization.Away x →+* E)
    (he : ∀ a, g (algebraMap A _ a) = f a) (z : E) : Away f x z ↔ g.IsIntegralElem z := by
  rw [restrict_iff (Submonoid.powers x) f g he]
  simp only [Away,Subtype.exists,Submonoid.mem_powers_iff,exists_prop,exists_exists_eq_and,map_pow]

theorem integral_congr (e : A ≃+* D) (g : D →+* E) (z : E) :
    (g.comp e.toRingHom).IsIntegralElem z ↔ g.IsIntegralElem z := by
  refine ⟨RingHom.IsIntegralElem.of_comp,fun h => ?_⟩
  have eq : (g.comp e.toRingHom).comp e.symm.toRingHom = g := by ext a; simp
  apply RingHom.IsIntegralElem.of_comp (f := e.symm.toRingHom)
  rwa [eq]

variable {R : Type} [CommRing R] [Algebra R A] [Algebra R D]

theorem overlap (f : A →+* E) (g : D →+* E) (x : A) (y : D)
    (hc : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h : f x * g y = 1) (ax : Axis R x) (ay : Axis R y) :
    ∀ z, Away f x z ↔ Away g y z := by
  obtain ⟨e,he⟩ := glue ax ay
  have hy : IsUnit (g y) := isUnit_of_mul_isUnit_right (x := f x) (h ▸ isUnit_one)
  let b : Localization.Away y →+* E := IsLocalization.Away.lift y hy
  have hb (a) : b (algebraMap D _ a) = g a := IsLocalization.Away.lift_eq y hy a
  let a := b.comp e.toRingEquiv.toRingHom
  let := (g.comp (algebraMap R D)).toAlgebra
  let F : A →ₐ[R] E := { f with commutes' := hc }
  let G : A →ₐ[R] E := { a.comp (algebraMap A _) with
    commutes' := fun r => by
      change b (e (algebraMap A _ (algebraMap R _ r))) = g (algebraMap R _ r)
      rw [← IsScalarTower.algebraMap_apply,e.commutes,IsScalarTower.algebraMap_apply R D,hb] }
  have eq : G = F := by
    apply (ax E (f x) (isUnit_of_mul_isUnit_left (y := g y) (h ▸ isUnit_one))).unique _ rfl
    change b (e (algebraMap A _ x)) = _
    apply hy.mul_right_cancel
    rw [h,← hb,← map_mul,he,map_one]
  intro z
  rw [away_iff f x a (fun t => DFunLike.congr_fun eq t),away_iff g y b hb]
  exact integral_congr e.toRingEquiv b z

theorem invariant {B : Type} [Field B] [Algebra B E] (f : A →+* B) (σ : E ≃ₐ[B] E)
    (z : E) (h : ((algebraMap B E).comp f).IsIntegralElem z) :
    ((algebraMap B E).comp f).IsIntegralElem (σ z) := by
  have eq : σ.toRingEquiv.toRingHom.comp ((algebraMap B E).comp f) = (algebraMap B E).comp f :=
    RingHom.ext fun a => σ.commutes (f a)
  exact eq ▸ h.map σ.toRingEquiv.toRingHom

end Mathieu.LocalTails.Global
