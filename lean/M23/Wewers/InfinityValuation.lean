import M23.Wewers.InfinityUnique
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
The quotient's unique normalized valuation over infinity. Pull the X-adic
valuation back along the constructed series embedding. The explicit parameter
makes the pullback surjective, so no further ramification factor occurs.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open PowerSeries WithZero

namespace Infinity
open IsDedekindDomain

variable (k : Type) [Field k]

private def xPrime : HeightOneSpectrum (PowerSeries k) :=
  ⟨Ideal.span {X},Ideal.isPrime_span_singleton_of_prime prime_X,Ideal.span_singleton_eq_bot.not.mpr X_ne_zero⟩

def seriesVal : Valuation (Fr k) ℤᵐ⁰ := (xPrime k).valuation (Fr k)

theorem seriesVal_unit {u : PowerSeries k} (hu : IsUnit u) : seriesVal k (inc k u) = 1 := by
  apply ((xPrime k).valuation_eq_one_iff_notMem (K := Fr k)).mpr
  change u ∉ (Ideal.span {X} : Ideal (PowerSeries k))
  rw [Ideal.mem_span_singleton,X_dvd_iff]
  exact (isUnit_iff_constantCoeff.mp hu).ne_zero

theorem seriesVal_order {d : ℕ} {f : PowerSeries k} (hf : f.order = ↑d) :
    seriesVal k (inc k f) = exp (-(d : ℤ)) := by
  obtain ⟨u,rfl⟩ := (associated_X_pow hf).symm
  have hx : seriesVal k (inc k X) = exp (-1) := by
    unfold seriesVal inc
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton _ X_ne_zero rfl]
  rw [map_mul,map_pow,Valuation.map_mul,Valuation.map_pow,seriesVal_unit k u.isUnit,
    hx,mul_one,← exp_nsmul,smul_neg,nsmul_one]

private theorem value_all {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰}
    {t : K} (ht : v t = exp (-1)) (m : ℤ) : v (t ^ (-m)) = exp m := by
  rw [map_zpow₀,ht,← exp_zsmul,zsmul_eq_mul]; simp

theorem value_surjective {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰}
    {t : K} (ht : v t = exp (-1)) : Function.Surjective v := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0,(map_zero _).trans ha.symm⟩
  exact ⟨_,(value_all ht a.log).trans (exp_log ha)⟩

private theorem discrete_step {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  by_cases ha : a = 0
  · rw [ha];exact zero_le
  rw [← exp_log ha,← exp_zero,exp_lt_exp] at h
  rw [← exp_log ha,exp_le_exp]
  omega

theorem normalized_eq {K : Type*} [Field K] {v w : Valuation K ℤᵐ⁰}
    (he : v.IsEquiv w) (hw : Function.Surjective w) {t : K} (ht : v t = exp (-1)) : w = v := by
  have hs : (exp (-1) : ℤᵐ⁰) < 1 := by rw [← exp_zero,exp_lt_exp];decide
  have ht' : w t = exp (-1) := by
    obtain ⟨a,ha⟩ := hw (exp (-1))
    apply le_antisymm (discrete_step (he.lt_one_iff_lt_one.mp (ht ▸ hs)))
    rw [← ha,← he.le_iff_le,ht]
    exact discrete_step (he.lt_one_iff_lt_one.mpr (ha ▸ hs))
  ext x
  by_cases h : v x = 0
  · rw [h,he.eq_zero.mp h]
  have hx := (value_all ht (v x).log).trans (exp_log h)
  exact (he.eq_iff.mp hx).symm.trans ((value_all ht' (v x).log).trans (exp_log h))

end Infinity

namespace Tail
open Infinity

variable (i : Tail) (k : Type) [Field k] [CharP k 23]
  (K : Type*) [Field K] [Algebra k K] [Algebra (i.Source k) K]
  [IsFractionRing (i.Source k) K] [IsScalarTower k (i.Source k) K]

/-- The valuation is multiplicative. A pole of order m has value exp m. -/
theorem normalized_pole :
    let F := algebraMap (i.Source k) K
    let x := F (i.coeff k Polynomial.X)
    let y := F (i.radical k)
    ∃ v : Valuation K ℤᵐ⁰, v.IsTrivialOn k ∧ Function.Surjective v ∧
      v (F (i.target k)) = exp 23 ∧ v x = exp (i.n : ℤ) ∧
      v y = exp ((i.Q k).natDegree : ℤ) ∧ v (i.sourceParameter x y) = exp (-1) := by
  intro F x y
  obtain ⟨U,q,hU,hu,hq,ho,_⟩ := i.infinity_quotient k
  obtain ⟨f,hf,hx,ht⟩ := i.quotient_embedding k U q hU hu hq
  obtain ⟨r,z,hr,hr',hz,hz'⟩ := i.pole_orders k U q hU hq f hx ht
  let g : K →ₐ[k] Fr k := IsFractionRing.liftAlgHom hf
  let v := (seriesVal k).comap g.toRingHom
  have hg (b : i.Source k) : g (F b) = f b := IsFractionRing.lift_algebraMap
    (g := f.toRingHom) hf _
  have hpar : v (i.sourceParameter x y) = exp (-1) := by
    have hmap : g (i.sourceParameter x y) = i.sourceParameter (g x) (g y) := by
      cases i <;> simp only [sourceParameter,map_inv₀,map_div₀,map_pow]
    change seriesVal k (g _) = _
    rw [hmap,show g x = _ from hg _,show g y = _ from hg _,hz]
    exact seriesVal_order k (d := 1) hz'
  refine ⟨v,⟨fun a ha => ?_⟩,value_surjective hpar,?_,?_,?_,hpar⟩
  · change seriesVal k (g _) = _
    rw [g.commutes]
    exact seriesVal_unit k ((isUnit_iff_ne_zero.mpr ha).map (algebraMap k (PowerSeries k)))
  · change seriesVal k (g (F _)) = _
    rw [hg,ht,Valuation.map_inv,seriesVal_order k (d := 23) ho,← exp_neg,neg_neg]
    norm_num
  · change seriesVal k (g x) = _
    rw [show g x = _ from hg _,hx,Valuation.map_inv,seriesVal_order k (order_X_pow _),
      ← exp_neg,neg_neg]
  · change seriesVal k (g y) = _
    rw [show g y = _ from hg _,← inv_inv (f _),hr,Valuation.map_inv,seriesVal_order k hr',
      ← exp_neg,neg_neg]

theorem normalized_pole_unique : ∃! v : Valuation K ℤᵐ⁰,
    v.IsTrivialOn k ∧ Function.Surjective v ∧
      1 < v (algebraMap (i.Source k) K (i.target k)) := by
  obtain ⟨v,hv,hvs,ht,_,_,hz⟩ := i.normalized_pole k K
  have h : 1 < v (algebraMap (i.Source k) K (i.target k)) := by
    rw [ht,← exp_zero,exp_lt_exp];decide
  refine ⟨v,⟨hv,hvs,h⟩,?_⟩
  rintro w ⟨hw,hws,hw'⟩
  exact normalized_eq (i.pole_unique k v w h hw') hws hz

end Tail
end Mathieu.LocalTails
