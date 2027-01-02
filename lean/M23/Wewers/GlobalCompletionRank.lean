import M23.Wewers.GlobalCompletionAxis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Free

/-! A monic relation of degree below 253 on the source parameter
would retain its leading coefficient in the truncated special axis.
Normality of the target identifies its integral and field minimal
polynomials. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
section
open PowerSeries
variable {A B k : Type} [CommRing A] [CommRing B] [Field k]

theorem axis_degree (a : A →+* PowerSeries k)
    (ha : ∀ y n, 0 < n → n < 253 → PowerSeries.coeff n (a y) = 0)
    {p : Polynomial A} (hp : p.Monic) (he : Polynomial.eval₂ a X p = 0) :
    253 ≤ p.natDegree := by
  by_contra! hl
  have h := congrArg (PowerSeries.coeff (R := k) p.natDegree) he
  rw [Polynomial.eval₂_eq_sum_range,map_sum,map_zero,
    Finset.sum_eq_single_of_mem p.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))] at h
  · rw [hp.coeff_natDegree,map_one,one_mul,coeff_X_pow_self] at h
    exact one_ne_zero h
  · intro i hi hn
    have hi' := Finset.mem_range.mp hi
    rw [coeff_mul_X_pow',ite_eq_left (by omega)]
    exact ha _ _ (by omega) (by omega)

attribute [local instance] FractionRing.liftAlgebra

theorem degree_detection [IsDomain A] [IsDomain B] [IsIntegrallyClosed A]
    (g : A →+* B) (hi : Function.Injective g) (hf : g.Finite)
    (x : B) (a : B →+* PowerSeries k) (hx : a x = X)
    (ha : ∀ y n, 0 < n → n < 253 → PowerSeries.coeff n (a (g y)) = 0) :
    let f := IsFractionRing.map (K := FractionRing A) (L := FractionRing B) hi
    253 ≤ Module.finrank f.fieldRange (FractionRing B) := by
  intro f
  let := g.toAlgebra
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Finite A B := hf
  let K := FractionRing A
  let L := FractionRing B
  let j := f.codRestrict f.fieldRange (fun t => f.mem_fieldRange_self t)
  have hj : Function.Surjective j := by
    rintro ⟨_,y,rfl⟩
    exact ⟨_,rfl⟩
  let e := RingEquiv.ofBijective j ⟨j.injective,hj⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl L) rfl]
  have hint : IsIntegral A x := Algebra.IsIntegral.isIntegral _
  refine le_trans ?_ (minpoly.natDegree_le (A := K) (algebraMap B L x))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hint,
    (minpoly.monic hint).natDegree_map]
  apply axis_degree (a.comp g) ha (minpoly.monic hint)
  have h := congrArg a (minpoly.aeval A x)
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,hx,map_zero] at h
  exact h

end

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {c d : R} {hc : ¬ IsUnit c} {hd : ¬ IsUnit d}
    [IsDomain (Hat c hc)] [IsDomain (Hat d hd)] [IsIntegrallyClosed (Hat d hd)]

theorem rank_lower (g : Hat d hd →+* Hat c hc) (hi : Function.Injective g) (hf : g.Finite)
    (hg : ∀ r, g (coeff d hd r) = coeff c hc r)
    {Z W : Hat c hc}
    (ga : g (img d hd (u d)) = (img c hc (u c)^23*Z)^11)
    (gb : g (img d hd (v d)) = (img c hc (v c)^23*W)^11) :
    let f := IsFractionRing.map (K := FractionRing (Hat d hd)) (L := FractionRing (Hat c hc)) hi
    253 ≤ Module.finrank f.fieldRange (FractionRing (Hat c hc)) := by
  obtain ⟨a,hx,ha⟩ := axis_constants g hg ga gb
  exact degree_detection g hi hf _ a hx ha

end Mathieu.LocalTails.IntegralNode
