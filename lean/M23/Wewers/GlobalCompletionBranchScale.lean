import M23.Wewers.GlobalCompletionBranchQuotient
import M23.Wewers.GlobalCompletionAction
import M23.Wewers.CentralGalois

/-! The horizontal generator acts contravariantly on rings. Its
map from the section labelled rotate i to the section i multiplies
the translated parameter by η. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial
variable {R : Type} [CommRing R] {η : R}
local notation "S" => PowerSeries R

theorem point_rotate (hη : IsPrimitiveRoot η 11) (ζ : R) (j : Position) (s : Bool) (i : Fin 11) :
    point η ζ j s (rotate i) = η * point η ζ j s i := by
  have hz : η ^ index (rotate i) = η * η ^ index i := by
    rw [← pow_succ']
    rcases (show ∀ j, index (rotate j) = index j + 1 ∨
        (index (rotate j) = 0 ∧ index j + 1 = 11) by decide) i with h | ⟨h,k⟩
    · rw [h]
    · rw [h,k,pow_zero,hη.pow_eq_one]
  rw [point,point,hz,mul_left_comm]

def scalePoly (u : R) : R[X] →+* R[X] := eval₂RingHom C (C u * X)

theorem scalePoly_C (u r : R) : scalePoly u (C r) = C r := eval₂_C _ _
theorem scalePoly_X (u : R) : scalePoly u X = C u * X := eval₂_X _ _

theorem scalePoly_comp {u v : R} (h : v * u = 1) :
    (scalePoly u).comp (scalePoly v) = RingHom.id R[X] := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,scalePoly_C,scalePoly_C]
    rfl
  · rw [RingHom.comp_apply,scalePoly_X,map_mul,scalePoly_C,scalePoly_X,
      ← mul_assoc,← map_mul,h,map_one,one_mul]
    rfl

def rotatePoly (hη : IsPrimitiveRoot η 11) : R[X] ≃+* R[X] :=
  RingEquiv.ofRingHom (scalePoly η) (scalePoly (η^10))
    (scalePoly_comp ((pow_succ _ _).symm.trans hη.pow_eq_one))
    (scalePoly_comp ((pow_succ' _ _).symm.trans hη.pow_eq_one))

def rotateSeries (hη : IsPrimitiveRoot η 11) : S ≃+* S :=
  RingEquiv.ofRingHom (PowerSeries.rescale η) (PowerSeries.rescale (η^10))
    (by rw [← PowerSeries.rescale_mul,← pow_succ,hη.pow_eq_one,PowerSeries.rescale_one])
    (by rw [← PowerSeries.rescale_mul,← pow_succ',hη.pow_eq_one,PowerSeries.rescale_one])

theorem rescale_C (u r : R) : PowerSeries.rescale u (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  rw [PowerSeries.coeff_rescale]
  cases n <;> simp

theorem rotated_translation (hη : IsPrimitiveRoot η 11) (ζ : R)
    (j : Position) (s : Bool) (i : Fin 11) (p : R[X]) :
    rotateSeries hη (translation (point η ζ j s (rotate i)) p) =
      translation (point η ζ j s i) (rotatePoly hη p) := by
  apply DFunLike.congr_fun (f := (PowerSeries.rescale η).comp
      (translation (point η ζ j s (rotate i))))
    (g := (translation (point η ζ j s i)).comp (scalePoly η))
  apply Polynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,RingHom.comp_apply,scalePoly_C,translation,translation,
      coe_eval₂RingHom,coe_eval₂RingHom,eval₂_C,eval₂_C,rescale_C]
  · rw [RingHom.comp_apply,RingHom.comp_apply,scalePoly_X,map_mul,translation,translation,
      coe_eval₂RingHom,coe_eval₂RingHom,eval₂_C,eval₂_X,eval₂_X,
      map_add,PowerSeries.rescale_X,rescale_C,point_rotate hη,map_mul,mul_add]

end Mathieu.LocalTails.Central.Branch
