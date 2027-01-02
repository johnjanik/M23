import M23.Wewers.GlobalCompletionBranch
import M23.Wewers.GlobalBase

/-! Normalization is unchanged by the integral intermediate line a,
where the invariant parameter is t = a^11. The two closures are equal
as subrings of the given auxiliary field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial

private theorem integral_comp_iff {A B E : Type} [CommRing A] [CommRing B] [CommRing E]
    {f : A →+* B} (hf : f.IsIntegral) (g : B →+* E) (z : E) :
    (g.comp f).IsIntegralElem z ↔ g.IsIntegralElem z := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral A B := ⟨hf⟩
  exact ⟨RingHom.IsIntegralElem.of_comp,isIntegral_trans (R := A) (A := B) z⟩

variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "Q" => (quotientBase (FractionRing R))
local notation "B" => RatFunc (FractionRing R)
local notation "ρ" => algebraMap R (FractionRing R)

omit [IsDomain R] in
theorem integral_expand : (expand R 11).toRingHom.IsIntegral := by
  let f := (expand R 11).toRingHom
  have hx : f.IsIntegralElem X := by
    refine ⟨X^11-C X,monic_X_pow_sub_C X (by decide),?_⟩
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    exact sub_eq_zero.mpr (expand_X 11).symm
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact (show f (C a) = C a from expand_C _ _ ) ▸ f.isIntegralElem_map
  | add _ _ ha hb => exact RingHom.IsIntegralElem.add _ ha hb
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    exact RingHom.IsIntegralElem.mul _ ih hx

variable (R) in
def base :
    R[X] →+* quotientBase (FractionRing R) :=
  eval₂RingHom ((algebraMap K Q).comp ρ)
    (Global.baseX K)

theorem base_C (r : R) : base R (C r) = algebraMap K Q (ρ r) := eval₂_C _ _
theorem base_X : algebraMap Q B (base R X) = RatFunc.X^11 :=
    congrArg (algebraMap Q B) (eval₂_X _ _)

theorem generic_C (r : R) : generic R (C r) = RatFunc.C (ρ r) := by
  change algebraMap (Polynomial K) B ((C r).map ρ) = _
  rw [map_C,RatFunc.algebraMap_C]

theorem generic_X : generic R X = RatFunc.X := by
  change algebraMap (Polynomial K) B (X.map ρ) = _
  rw [map_X,RatFunc.algebraMap_X]

theorem base_factor : (algebraMap Q B).comp (base R) =
    (generic R).comp (expand R 11).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro r
    change algebraMap Q B (base R (C r)) = generic R (expand R 11 (C r))
    rw [base_C,expand_C,generic_C,← IsScalarTower.algebraMap_apply,RatFunc.algebraMap_eq_C]
  · change algebraMap Q B (base R X) = generic R (expand R 11 X)
    rw [base_X,expand_X,map_pow,generic_X]

theorem base_injective : Function.Injective (base R) := by
  have h : Function.Injective ((algebraMap Q B).comp (base R)) := by
    rw [base_factor]
    exact generic_injective.comp (expand_injective (by decide : 0 < 11))
  exact fun _ _ e => h (congrArg (algebraMap Q B) e)

theorem base_fraction : let := (base R).toAlgebra
    IsFractionRing R[X] Q := by
  apply Global.fraction_of_generate _ base_injective
  intro M hm
  apply Global.baseX_generate (R := R)
  · intro r
    rw [← base_C]
    exact hm _
  · exact (show base R X = Global.baseX K from eval₂_X _ _) ▸ hm X

theorem closure_eq (E : Type) [Field E] [Algebra B E] :
    (let := ((algebraMap Q E).comp (base R)).toAlgebra
     (integralClosure R[X] E).toSubring) =
    (let := ((algebraMap B E).comp (generic R)).toAlgebra
     (integralClosure R[X] E).toSubring) := by
  ext z
  change ((algebraMap Q E).comp (base R)).IsIntegralElem z ↔
    ((algebraMap B E).comp (generic R)).IsIntegralElem z
  rw [IsScalarTower.algebraMap_eq Q B E,RingHom.comp_assoc,base_factor,← RingHom.comp_assoc]
  exact integral_comp_iff integral_expand _ _

end Mathieu.LocalTails.Central.Branch
