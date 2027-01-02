import M23.Wewers.GlobalAtlas
import M23.Wewers.GlobalCompletionFinite

/-! The four target charts, the intermediate central affine open,
and the finite normalizations in one generic field. The same field
action preserves the normalized rings and their principal opens.
The equalities on intersections therefore respect that action. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open IntegralNode Central Polynomial
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "Q" => (quotientBase (FractionRing R))
local notation "ρ" => algebraMap R (FractionRing R)

theorem tail_scale (d : R) (hd : d ≠ 0) (rev : Bool) :
    tailBase d rev X * algebraMap K Q (ρ d) = oriented rev (baseX K) := by
  rw [tailBase_X,← chartBase_C d rev,← uv,map_mul,mul_comm (chartBase K d rev (u d)),
    inv_mul_cancel_left₀ (base_v_ne d hd rev),chartBase_u]

theorem tail_injective (d : R) (hd : d ≠ 0) (rev : Bool) :
    Function.Injective (tailBase d rev) := by
  have ht : Transcendental K (baseX K) := by
    intro h
    exact (RatFunc.transcendental_X : Transcendental K (RatFunc.X : RatFunc K)).pow (by decide : 0 < 11)
      (h.algHom (quotientBase K).val)
  have hx : Transcendental K (tailBase d rev X) := by
    intro h
    have e := h.mul (isAlgebraic_algebraMap (A := Q) (ρ d))
    rw [tail_scale d hd] at e
    cases rev
    · exact ht e
    · exact ht (IsAlgebraic.inv_iff.mp e)
  have he : tailBase d rev =
      (aeval (R := K) (tailBase d rev X)).toRingHom.comp (mapRingHom ρ) := by
    apply Polynomial.ringHom_ext
    · intro r
      change tailBase d rev (C r) = aeval (tailBase d rev X) ((C r).map ρ)
      rw [tailBase_C,map_C,aeval_C]
    · change tailBase d rev X = aeval (tailBase d rev X) (X.map ρ)
      rw [map_X,aeval_X]
  rw [he]
  exact (transcendental_iff_injective.mp hx).comp
    (Polynomial.map_injective _ (IsFractionRing.injective R K))

theorem tail_fraction (d : R) (hd : d ≠ 0) (rev : Bool) :
    let := (tailBase d rev).toAlgebra
    IsFractionRing R[X] Q := by
  apply fraction_of_generate _ (tail_injective d hd rev)
  intro M hm
  have hc (r : R) : algebraMap K Q (ρ r) ∈ M := (tailBase_C d rev r) ▸ hm (C r)
  apply baseX_generate M hc
  have h := M.mul_mem (hm X) (hc d)
  rw [tail_scale d hd] at h
  cases rev
  · exact h
  · simpa only [oriented,ite_true,inv_inv] using M.inv_mem h

structure FiniteChart {A : Type} [CommRing A] (f : A →+* Q)
    (E : Type) [Field E] [Algebra Q E] : Prop where
  fraction : let := f.toAlgebra; IsFractionRing A Q
  finite : let := ((algebraMap Q E).comp f).toAlgebra
           Module.Finite A (integralClosure A E)
  generic : let := ((algebraMap Q E).comp f).toAlgebra
            IsFractionRing (integralClosure A E) E
  action : ∀ (σ : E ≃ₐ[Q] E) z, ((algebraMap Q E).comp f).IsIntegralElem z →
            ((algebraMap Q E).comp f).IsIntegralElem (σ z)
  opens : ∀ x (σ : E ≃ₐ[Q] E) z, Away ((algebraMap Q E).comp f) x (σ z) ↔
            Away ((algebraMap Q E).comp f) x z

theorem finiteChart {A : Type} [CommRing A] [IsDomain A] (f : A →+* Q)
    (hf : let := f.toAlgebra; IsFractionRing A Q)
    (E : Type) [Field E] [Algebra Q E] [FiniteDimensional Q E]
    (hfin : let := ((algebraMap Q E).comp f).toAlgebra
            Module.Finite A (integralClosure A E)) : FiniteChart f E := by
  refine ⟨hf,hfin,?_,invariant f,away_action f⟩
  let := f.toAlgebra
  let := ((algebraMap Q E).comp f).toAlgebra
  have : IsFractionRing A Q := hf
  have : IsScalarTower A Q E := .of_algebraMap_eq' rfl
  exact integralClosure.isFractionRing_of_finite_extension Q E

structure FiniteAtlas (d d' : R) (E : Type) [Field E] [Algebra Q E] : Prop where
  primitive : FiniteChart (chartBase K d false) E
  newNode : FiniteChart (chartBase K d' true) E
  primitiveTail : FiniteChart (tailBase d false) E
  newTail : FiniteChart (tailBase d' true) E
  branch : FiniteChart (Branch.base R) E
  primitiveAttach : Overlap (chartBase K d false) (tailBase d false) (v d) X E
  newAttach : Overlap (chartBase K d' true) (tailBase d' true) (v d') X E
  middle : Overlap (chartBase K d false) (chartBase K d' true) (u d) (u d') E
  central : Overlap (Branch.base R) (chartBase K d' true) X (u d') E

theorem finite_atlas [IsPrincipalIdealRing R] [CharZero R]
    (d d' : R) (hd : d ≠ 0) (hd' : d' ≠ 0) [IsDomain (Chart d)] [IsDomain (Chart d')]
    (h : let := (chartBase K d false).toAlgebra; IsFractionRing (Chart d) Q)
    (h' : let := (chartBase K d' true).toAlgebra; IsFractionRing (Chart d') Q)
    (E : Type) [Field E] [Algebra Q E] [FiniteDimensional Q E] : FiniteAtlas d d' E :=
  ⟨finiteChart _ h E (chart_finite d _ h E),
   finiteChart _ h' E (chart_finite d' _ h' E),
   finiteChart _ (tail_fraction d hd false) E (line_finite _ (tail_fraction d hd false) E),
   finiteChart _ (tail_fraction d' hd' true) E (line_finite _ (tail_fraction d' hd' true) E),
   finiteChart _ Branch.base_fraction E (line_finite _ Branch.base_fraction E),
   attach d hd false,attach d' hd' true,middle _ _,central _⟩

end Mathieu.LocalTails.Global
