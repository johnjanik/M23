import M23.Wewers.IntegralBranch
import M23.Wewers.IntegralNodeSeries
import M23.Wewers.InfinityCompletion
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.Algebra.Polynomial.Taylor

/-! The target of a marked Kummer section. Translation by its
coordinate identifies the adic completion on the integral affine line
with a single power series ring, and the global fractions are the
rational functions on the generic affine line. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial IntegralNode
open scoped nonZeroDivisors
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "S" => PowerSeries R

def generic (R : Type) [CommRing R] [IsDomain R] :
    R[X] →+* RatFunc (FractionRing R) :=
  (algebraMap (Polynomial (FractionRing R)) _).comp (mapRingHom (algebraMap R (FractionRing R)))

theorem generic_injective : Function.Injective (generic R) :=
  (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp
    (Polynomial.map_injective _ (IsFractionRing.injective R K))

theorem generic_fraction : let := (generic R).toAlgebra
    IsFractionRing R[X] (RatFunc K) := by
  let := (generic R).toAlgebra
  let := Polynomial.algebra R K
  have := Polynomial.isLocalization R⁰ K
  refine @IsFractionRing.of_field R[X] _ (RatFunc K) _ _
    ((faithfulSMul_iff_algebraMap_injective _ _).mpr generic_injective) ?_
  intro z
  let j := algebraMap (Polynomial K) (RatFunc K)
  have clear_den (p : Polynomial K) : ∃ a b, j p = generic R a / generic R b := by
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (R⁰.map (C : R →+* R[X])) p
    have hu : IsUnit (generic R b.val) :=
      (IsLocalization.map_units (Polynomial K) b).map j
    refine ⟨a,b.val,(eq_div_iff hu.ne_zero).mpr ?_⟩
    exact (map_mul j _ _).symm.trans (congrArg j h)
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Polynomial K) z
  obtain ⟨a,b,ha⟩ := clear_den p
  obtain ⟨c,d,hc⟩ := clear_den q
  change ∃ a b, j p / j q = generic R a / generic R b
  exact ⟨a*d,b*c,by rw [ha,hc,map_mul,map_mul]; simp only [div_eq_mul_inv,mul_inv,inv_inv];ring⟩

omit [IsDomain R] in
def translation (w : R) : R[X] →+* S :=
  eval₂RingHom PowerSeries.C (PowerSeries.X + PowerSeries.C w)

omit [IsDomain R] in
theorem translation_taylor (w : R) :
    translation w = coeToPowerSeries.ringHom.comp (taylorEquiv w).toRingEquiv.toRingHom := by
  apply Polynomial.ringHom_ext
  · intro r
    change eval₂ PowerSeries.C _ (C r) = ↑(taylor w (C r))
    rw [eval₂_C,taylor_C,Polynomial.coe_C]
  · change eval₂ (PowerSeries.C : R →+* S) (PowerSeries.X + PowerSeries.C w) X = (↑(taylor w X) : S)
    rw [eval₂_X,taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C]

omit [IsDomain R] in
theorem translation_injective (w : R) : Function.Injective (translation w) := by
  rw [translation_taylor]
  exact (Polynomial.coe_injective R).comp (taylorEquiv w).injective

end Mathieu.LocalTails.Central.Branch
