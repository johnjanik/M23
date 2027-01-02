import M23.Wewers.GlobalRegularLocal

/-! Every closed point of the normalized finite tail, its reciprocal
chart and the central and target affine lines has a DVR as local ring. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Polynomial Marking
variable {k : Type} [Field k]

theorem Marking.regular_polynomial (k : Type) [Field k] : RegularClosed k[X] :=
  regular_dedekind (Polynomial.not_isField k)

theorem Marking.regular_line (k : Type) [Field k] :
    RegularClosed (Algebra.adjoin k {(RatFunc.X : RatFunc k)}) := by
  let A := Algebra.adjoin k {(RatFunc.X : RatFunc k)}
  let f := (Polynomial.algEquivOfTranscendental k _ RatFunc.transcendental_X).toRingEquiv
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective f f.surjective
  apply regular_dedekind
  intro h
  have : (⊥ : Ideal A).IsMaximal := Ring.isField_iff_maximal_bot.mp h
  have hm := Ideal.comap_isMaximal_of_surjective f.toRingHom f.surjective (K:=⊥)
  apply Polynomial.not_isField k
  apply Ring.isField_iff_maximal_bot.mpr
  rwa [show Ideal.comap f.toRingHom ⊥ = ⊥ from
    (RingHom.injective_iff_ker_eq_bot f.toRingHom).mp f.injective] at hm

namespace Tail.InfinityChart
variable {i : Tail} [CharP k 23] (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

theorem regular_normalization (e : RatFunc k ≃ₐ[k] RatFunc k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) :
    let := (Affine.chart i e).toAlgebra
    RegularClosed (integralClosure k[X] (i.Closure k)) := by
  let := (Affine.chart i e).toAlgebra
  let B := integralClosure k[X] (i.Closure k)
  obtain ⟨hf,hd,_⟩ := Affine.normalization i e F
  have inj : Function.Injective (algebraMap k[X] B) := by
    intro a b h
    have he : Affine.chart i e a = Affine.chart i e b := congrArg (fun x : B => x.val) h
    exact IsFractionRing.injective k[X] (RatFunc k)
      (e.injective ((algebraMap (RatFunc k) (i.Closure k)).injective he))
  exact regular_dedekind (fun h => Polynomial.not_isField k (isField_of_isIntegral_of_isField inj h))

end Tail.InfinityChart
end Mathieu.LocalTails
