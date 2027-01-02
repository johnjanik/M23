import M23.Wewers.IntegralFunctions
import M23.Wewers.TailClosure
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! The two affine normalizations of each tail inside its labelled
function field. Reciprocal coordinates give the same open subring
after inverting the coordinate. The Mathieu actions on both charts
are restrictions of the very same action on the function field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.Affine
open Marking Polynomial
variable {k : Type} [Field k] (i : Tail) (e : RatFunc k ≃ₐ[k] RatFunc k)

def coordinate := e.toRingEquiv.toRingHom.comp (algebraMap k[X] (RatFunc k))

def chart : k[X] →+* i.Closure k := (algebraMap _ _).comp (coordinate e)

theorem chart_X : chart i e X = algebraMap _ _ (e RatFunc.X) := by
  unfold chart coordinate
  rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_X]
  rfl

theorem chart_C (a : k) : chart i e (C a) = algebraMap (RatFunc k) _ (RatFunc.C a) := by
  unfold chart coordinate
  rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C]
  exact congrArg (algebraMap (RatFunc k) _) (e.commutes a)

theorem fraction :
    let := (coordinate e).toAlgebra
    IsFractionRing k[X] (RatFunc k) := by
  let inj := IsFractionRing.injective k[X] (RatFunc k)
  let := (coordinate e).toAlgebra
  apply @IsFractionRing.of_field k[X] _ (RatFunc k) _ _
    ((faithfulSMul_iff_algebraMap_injective _ _).mpr (e.injective.comp inj))
  intro z
  refine ⟨(e.symm z).num,(e.symm z).denom,?_⟩
  exact (e.apply_symm_apply z).symm.trans
    ((congrArg e (RatFunc.num_div_denom (e.symm z)).symm).trans (map_div₀ _ _ _))

private theorem norm {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (u : k[X] →+* K) (hu : let := u.toAlgebra; IsFractionRing k[X] K)
    (F : (L ≃ₐ[K] L) ≃* M23) :
    let := ((algebraMap K L).comp u).toAlgebra
    let B := integralClosure k[X] L
    Module.Finite k[X] B ∧ IsDedekindDomain B ∧ IsFractionRing B L ∧
      ∃ A : M23 ≃* (B ≃ₐ[k[X]] B), ∀ g x, (A g x).val = F.symm g x.val := by
  let := u.toAlgebra
  have : IsFractionRing k[X] K := hu
  let := ((algebraMap K L).comp u).toAlgebra
  have : IsScalarTower k[X] K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosure k[X] L
  exact ⟨IsIntegralClosure.finite k[X] K L B, IsIntegralClosure.isDedekindDomain k[X] K L B,
    integralClosure.isFractionRing_of_finite_extension K L,
    F.symm.trans (galRestrict k[X] K L B),
    fun g x => algebraMap_galRestrict_apply k[X] (F.symm g) x⟩

variable [CharP k 23]

theorem normalization (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) :
    let := (chart i e).toAlgebra
    let B := integralClosure k[X] (i.Closure k)
    Module.Finite k[X] B ∧ IsDedekindDomain B ∧ IsFractionRing B (i.Closure k) ∧
      ∃ A : M23 ≃* (B ≃ₐ[k[X]] B), ∀ g x, (A g x).val = F.symm g x.val := by
  have := i.generic_galois k
  exact norm (coordinate e) (fraction e) F

section Overlap
variable {L : Type} [Field L]

/-- Membership after inverting the coordinate means that some power
of it clears the denominator into the integral closure. -/
def away (f : k[X] →+* L) : Set L :=
  {x | ∃ n : ℕ, f.IsIntegralElem (f X ^ n * x)}

omit [CharP k 23] in
private theorem transfer (f g : k[X] →+* L)
    (hc : ∀ a, g (C a) = f (C a)) (hx : f X * g X = 1) : away g ⊆ away f := by
  let U := Localization.Away (X : k[X])
  have hu : IsUnit (f X) := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hx)
  let w : U →+* L := IsLocalization.Away.lift X hu
  let t : U := IsLocalization.Away.invSelf (X : k[X])
  let h := eval₂RingHom ((algebraMap k[X] U).comp C) t
  have hw (x : k[X]) : w (algebraMap k[X] U x) = f x :=
    IsLocalization.Away.lift_eq X hu _
  have ht : w t = g X := by
    apply mul_left_cancel₀ hu.ne_zero
    rw [hx,← hw,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
  have eq : w.comp h = g := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,show h (C a) = algebraMap k[X] U (C a) from eval₂_C _ _,hw,hc]
    · rw [RingHom.comp_apply,show h X = t from eval₂_X _ _,ht]
  let := f.toAlgebra
  let := w.toAlgebra
  have : IsScalarTower k[X] U L := IsScalarTower.of_algebraMap_eq fun a => (hw a).symm
  rintro x ⟨n,hn⟩
  rw [← eq] at hn
  have hl : IsIntegral U ((w.comp h) X ^ n * x) := hn.of_comp
  have hz : IsIntegral U x := by
    have hh : IsIntegral U (f X) := by rw [← hw];exact isIntegral_algebraMap
    have h' := (hh.pow n).mul hl
    rwa [eq,← mul_assoc,← mul_pow,hx,one_pow,one_mul] at h'
  obtain ⟨⟨y,m,hm⟩,hm'⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (X : k[X])) x hz
  rw [Submonoid.smul_def,Algebra.smul_def] at hm'
  change IsIntegral k[X] (f y * x) at hm'
  rw [← hm,map_pow] at hm'
  exact ⟨m,hm'⟩

omit [CharP k 23] in
theorem overlap :
    away (chart i (AlgEquiv.refl (R := k))) = away (chart i (invert k)) := by
  have hx : chart i (AlgEquiv.refl (R := k)) X * chart i (invert k) X = 1 := by
    rw [chart_X,chart_X,show (AlgEquiv.refl (R := k)) (RatFunc.X : RatFunc k) = RatFunc.X from rfl,invert_X,← map_mul,
      mul_inv_cancel₀ RatFunc.X_ne_zero,map_one]
  exact Set.Subset.antisymm (transfer _ _ (fun a => by rw [chart_C,chart_C])
    ((mul_comm _ _).trans hx)) (transfer _ _ (fun a => by rw [chart_C,chart_C]) hx)

end Overlap

omit [CharP k 23] in
/-- The denominator description is exactly the image of the localization
of the normalized chart, embedded in the common function field. -/
theorem localization :
    let := (chart i e).toAlgebra
    let B := integralClosure k[X] (i.Closure k)
    let A := Localization.Away (algebraMap k[X] B X)
    ∃ l : A →+* i.Closure k, Function.Injective l ∧
      (∀ b : B, l (algebraMap B A b) = b.val) ∧ Set.range l = away (chart i e) := by
  let := (chart i e).toAlgebra
  let B := integralClosure k[X] (i.Closure k)
  let t : B := algebraMap k[X] B X
  let A := Localization.Away t
  have ht : chart i e X ≠ 0 := by
    rw [chart_X]
    exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  let l : A →+* i.Closure k := IsLocalization.Away.lift t (g := B.val.toRingHom)
    (isUnit_iff_ne_zero.mpr ht)
  have hl (b : B) : l (algebraMap B A b) = b.val := IsLocalization.Away.lift_eq t _ b
  have hlt : l (algebraMap B A t) = chart i e X := hl _
  refine ⟨l,?_,hl,?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers t) l).mpr
    intro a b
    exact ⟨congrArg l,fun h => congrArg _ (Subtype.ext ((hl a).symm.trans (h.trans (hl b))))⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj t y
    have eq := congrArg l hb
    rw [map_mul,map_pow,hlt,hl,mul_comm] at eq
    exact ⟨n,eq.symm ▸ b.property⟩
  rintro ⟨n,hn⟩
  let b : B := ⟨_,hn⟩
  let s : A := IsLocalization.Away.invSelf t
  have hs : chart i e X * l s = 1 := by
    rw [← hlt,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
  refine ⟨algebraMap B A b * s^n,?_⟩
  rw [map_mul,hl,map_pow,show b.val = chart i e X ^ n * x from rfl,
      mul_comm _ x,mul_assoc,← mul_pow,hs,one_pow,mul_one]

end Mathieu.LocalTails.Tail.Affine
