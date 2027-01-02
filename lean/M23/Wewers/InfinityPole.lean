import M23.Wewers.InfinityDivisor
import M23.Wewers.InfinityPlace
import Mathlib.Algebra.Polynomial.Reverse

/-!
Embed the affine coordinate ring in the fraction field of k[[X]].
The target pole and the source parameter can both be read in this
embedding, separately from the tame base change on the Galois closure.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open PowerSeries Infinity

variable (i : Tail) (k : Type) [Field k]

private theorem transcendental_parameter (n : ℕ) (hn : 0 < n) :
    Transcendental k ((inc k (X ^ n))⁻¹) := by
  have hx : Transcendental k (inc k X) := by
    rw [transcendental_iff_injective]
    let j := (inc k).comp (Polynomial.coeToPowerSeries.ringHom (R := k))
    have he : (Polynomial.aeval (inc k X) : Polynomial k →ₐ[k] Fr k).toRingHom = j := by
      apply Polynomial.ringHom_ext
      · intro a
        change Polynomial.aeval _ _ = inc k (↑(Polynomial.C a : Polynomial k))
        rw [Polynomial.aeval_C,Polynomial.coe_C];rfl
      · change Polynomial.aeval _ _ = inc k (↑(Polynomial.X : Polynomial k))
        rw [Polynomial.aeval_X,Polynomial.coe_X]
    change Function.Injective (Polynomial.aeval (inc k X) : Polynomial k →ₐ[k] Fr k).toRingHom
    rw [he]
    exact (inc_inj k).comp (Polynomial.coe_injective k)
  rw [map_pow]
  exact fun h => hx.pow hn (IsAlgebraic.inv_iff.mp h)

private theorem injective_source (f : i.Source k →ₐ[k] Fr k)
    (hf : f (i.coeff k Polynomial.X) = (inc k (X^i.n))⁻¹) : Function.Injective f := by
  have hn := (i.monic_degree k).2.2.1
  let _ := i.chart_domain k
  let b := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C (i.Q k) hn.ne')
  let _ : Module.Finite (Polynomial k) (i.Source k) := Module.Finite.of_basis b.basis
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  by_contra h
  obtain ⟨p,hp,r,hr⟩ :=
    (IsAlgebraic.of_finite (Polynomial k) z).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero h)
  change i.coeff k p = z * r at hr
  have e := congrArg f hr
  rw [map_mul,hz,zero_mul,coeff,← coordinates] at e
  exact transcendental_parameter k _ hn ⟨p,hp,by rw [← hf];exact e⟩

variable [CharP k 23]

theorem quotient_embedding (U q : PowerSeries k) (hU : constantCoeff U = 1)
    (hu : U^i.n = i.recip (X^i.n)) (hq : q*U = X^23) :
    ∃ f : i.Source k →ₐ[k] Fr k, Function.Injective f ∧
      f (i.coeff k Polynomial.X) = (inc k (X^i.n))⁻¹ ∧ f (i.target k) = (inc k q)⁻¹ := by
  have : CharP (Fr k) 23 := CharP.of_ringHom_of_ne_zero (algebraMap k (Fr k)) 23 (by decide)
  let x := (inc k (X ^ i.n))⁻¹
  let t := (inc k q)⁻¹
  have hx : inc k (X ^ i.n) ≠ 0 := inc_ne (pow_ne_zero _ X_ne_zero)
  have hU' : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (hU ▸ isUnit_one)
  have hq' : q ≠ 0 := left_ne_zero_of_mul (hq ▸ pow_ne_zero 23 X_ne_zero)
  have ht : t ≠ 0 := inv_ne_zero (inc_ne hq')
  have e : Polynomial.aeval x (i.Q k) * Polynomial.aeval x (i.H k)^i.n = t^i.n := by
    rw [← map_pow,← map_mul,Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    change (((i.prodQ k).map (algebraMap k (Fr k))).eval x) = _
    have em : (i.prodQ k).map (algebraMap k (Fr k)) = i.prodQ (Fr k) := by
      rw [prodQ,Polynomial.map_mul,Polynomial.map_pow,(i.map_equations _ _).1,
        (i.map_equations _ _).2.1];rfl
    rw [em,show x = _ from rfl, i.recip_eq _ _ hx,← i.recip_map,← hu,
      ← map_pow,← pow_mul,mul_comm i.n, pow_mul,← hq, mul_pow,map_mul,
      show t = _ from rfl, inv_pow,← map_pow,div_mul_eq_div_div,
      div_right_comm,div_self (inc_ne (pow_ne_zero _ hU'.ne_zero)),one_div]
  have hh : Polynomial.aeval x (i.H k) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (i.monic_degree k).2.2.1.ne',mul_zero] at e
    exact pow_ne_zero _ ht e.symm
  have hy : (t / Polynomial.aeval x (i.H k))^i.n = Polynomial.aeval x (i.Q k) := by
    rw [div_pow,← e,mul_div_cancel_right₀ _ (pow_ne_zero _ hh)]
  obtain ⟨f,fx,fy⟩ := chart_point _ _ _ _ hy
  refine ⟨f,i.injective_source k f fx,fx,?_⟩
  rw [target,TailBasis.parameter,map_mul,fy,← coordinates,fx,div_mul_cancel₀ _ hh]

end Mathieu.LocalTails.Tail
