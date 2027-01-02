import M23.Wewers.GlobalCompletionBranchBasis

/-! The embedding of the actual generic auxiliary field at a marked
section. The image of the cleared coordinate, rather than a choice
of an abstract field isomorphism, singles out the normalization. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "B" => RatFunc (FractionRing R)
local notation "S" => PowerSeries R
local notation "L" => FractionRing (PowerSeries R)
local notation "j₀" => algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
local notation "ρ" => algebraMap R (FractionRing R)

def numerator (η : R) (j : Position) := factors (11-jump j) η 1
def denominator (η ζ : R) (j : Position) := factors (11-jump j) η (ζ ^ exponent (flip j))

theorem generic_denominator (η ζ : R) (j : Position) :
    generic R (denominator η ζ j) ≠ 0 := by
  change algebraMap (Polynomial K) B ((factors _ _ _).map ρ) ≠ 0
  rw [factors_map]
  exact RatFunc.algebraMap_ne_zero (factors_ne_zero _ _ _)

theorem generic_equation (η ζ : R) (j : Position) :
    equation (ρ η) (ρ ζ) j = X^23 - C (generic R (numerator η j) / generic R (denominator η ζ j)) := by
  unfold equation ratio location generic numerator denominator
  simp only [RingHom.comp_apply,coe_mapRingHom,factors_map,map_one,map_pow]

omit [IsDomain R] in
theorem translation_rhs (η ζ : R) (j : Position) (b : Bool) (i : Fin 11) :
    let t := translation (point η ζ j b i)
    sectionRHS η ζ j b i = t (numerator η j) * t (denominator η ζ j)^22 := rfl

omit [IsDomain R] in
theorem cleared_equation {F : S} (f : S →+* S) (g : AdjoinRoot (eqn F) →+* S)
    (he : g.comp (AdjoinRoot.of (eqn F)) = f) :
    g (AdjoinRoot.root (eqn F)) ^ 23 = f F := by
  have h := AdjoinRoot.mk_self (f := eqn F)
  rw [eqn,map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  change AdjoinRoot.root (eqn F) ^ 23 = AdjoinRoot.of (eqn F) F at h
  exact (map_pow g _ _).symm.trans ((congrArg g h).trans (DFunLike.congr_fun he _))

theorem field_at_section (η ζ : R) (j : Position) (b : Bool) (i : Fin 11)
    (f : S →+* S) (hi : Function.Injective f)
    (g : AdjoinRoot (eqn (sectionRHS η ζ j b i)) →+* S)
    (he : g.comp (AdjoinRoot.of (eqn (sectionRHS η ζ j b i))) = f) :
    let E := Cover (ρ η) (ρ ζ) j
    let t := translation (point η ζ j b i)
    ∃ ι : E →+* L, (∀ a, ι (algebraMap B E (generic R a)) = j₀ (f (t a))) ∧
      ι (algebraMap B E (generic R (denominator η ζ j)) * AdjoinRoot.root (equation (ρ η) (ρ ζ) j)) =
        j₀ (g (AdjoinRoot.root (eqn (sectionRHS η ζ j b i)))) := by
  intro E t
  let := (generic R).toAlgebra
  have := generic_fraction (R := R)
  let q := ((j₀).comp f).comp t
  have hq : Function.Injective q := (IsFractionRing.injective S L).comp
    (hi.comp (translation_injective _))
  let e : B →+* L := IsFractionRing.lift hq
  have he' (a) : e (generic R a) = j₀ (f (t a)) :=
    IsFractionRing.lift_algebraMap hq a
  let d := generic R (denominator η ζ j)
  have hD : e d ≠ 0 := (map_ne_zero_iff e e.injective).mpr (generic_denominator η ζ j)
  let z := g (AdjoinRoot.root (eqn (sectionRHS η ζ j b i)))
  let y := j₀ z / e d
  have hp : j₀ z ^ 23 = e (generic R (numerator η j)) * e d ^ 22 := by
    rw [← map_pow,show z = _ from rfl,cleared_equation f g he,translation_rhs]
    rw [show d = _ from rfl,he',he',map_mul,map_pow,map_mul,map_pow]
  have hy : eval₂ e y (equation (ρ η) (ρ ζ) j) = 0 := by
    rw [generic_equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_div₀,sub_eq_zero]
    change (j₀ z / e d)^23 = _ / e d
    rw [div_pow,hp,show e d ^ 23 = e d * e d ^ 22 from pow_succ' _ 22]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  refine ⟨AdjoinRoot.lift e y hy,fun a => ?_,?_⟩
  · exact (AdjoinRoot.lift_of hy).trans (he' a)
  · rw [map_mul,AdjoinRoot.lift_root hy]
    change (AdjoinRoot.lift e y hy) (AdjoinRoot.of _ d) * y = j₀ z
    rw [AdjoinRoot.lift_of hy]
    exact mul_div_cancel₀ _ hD

end Mathieu.LocalTails.Central.Branch
