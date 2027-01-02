import M23.Wewers.RamifiedSheet
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Polynomial.Expand

/-!
Embed K(t) in a field containing k[[s]] with t = s^e. Rotation of
s by a primitive eth root fixes K(t). Its restriction to the splitting
field acts nontrivially on the ramified sheet after m steps if e ∤ m.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Ramified
open Polynomial

variable {K k : Type} [Field K] [Field k]

private def parameter (u : K →+* k) (e : ℕ) : K[X] →+* PowerSeries k :=
  coeToPowerSeries.ringHom.comp ((expand k e).toRingHom.comp (mapRingHom u))

private theorem parameter_inj (u : K →+* k) {e : ℕ} (he : 0 < e) :
    Function.Injective (parameter u e) :=
  (coe_injective k).comp ((expand_injective he).comp (Polynomial.map_injective u u.injective))

private theorem parameter_X (u : K →+* k) (e : ℕ) :
    parameter u e X = PowerSeries.X ^ e := by
  change (↑(expand k e (X.map u)) : PowerSeries k) = _
  rw [Polynomial.map_X,expand_X,coe_pow,coe_X]

private theorem parameter_C (u : K →+* k) (e : ℕ) (a : K) :
    parameter u e (C a) = PowerSeries.C (u a) := by
  change (↑(expand k e ((C a).map u)) : PowerSeries k) = _
  rw [Polynomial.map_C,expand_C,coe_C]

private def rotate {ζ : k} (hζ : ζ ≠ 0) : PowerSeries k ≃+* PowerSeries k where
  toFun := PowerSeries.rescale ζ
  invFun := PowerSeries.rescale ζ⁻¹
  left_inv f := by rw [PowerSeries.rescale_rescale, mul_inv_cancel₀ hζ, PowerSeries.rescale_one]; rfl
  right_inv f := by rw [PowerSeries.rescale_rescale, inv_mul_cancel₀ hζ, PowerSeries.rescale_one]; rfl
  map_add' := map_add _
  map_mul' := map_mul _

private theorem rotate_parameter (u : K →+* k) {e : ℕ} {ζ : k} (hζ : ζ ≠ 0)
    (hz : ζ ^ e = 1) (p : K[X]) :
    rotate hζ (parameter u e p) = parameter u e p := by
  suffices (PowerSeries.rescale ζ).comp (parameter u e) = parameter u e from
    DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,parameter_C]
    ext n
    rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
    split
    · subst n; rw [pow_zero,one_mul]
    · rw [mul_zero]
  · rw [RingHom.comp_apply,parameter_X,map_pow,PowerSeries.rescale_X,mul_pow,
      ← map_pow,hz,map_one,one_mul]

private theorem restricted {F M : Type} [Field F] [Field M] [IsAlgClosed M]
    (p : F[X]) (i : F →+* M) (τ : M ≃+* M) (fix : ∀ a, τ (i a) = i a)
    {x : M} (hx : x ∈ (p.map i).roots) (m : ℕ) (hm : (τ : M → M)^[m] x ≠ x) :
    ∃ g : p.Gal, g^m ≠ 1 := by
  let := i.toAlgebra
  let σ : M ≃ₐ[F] M := { τ with commutes' := fix }
  have : Fact ((p.map (algebraMap F M)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hy : x ∈ p.rootSet M := by
    classical
    rw [rootSet, Finset.mem_coe, Multiset.mem_toFinset]
    exact hx
  refine ⟨Gal.restrict p M σ, fun he => hm ?_⟩
  have h := Gal.restrict_smul (σ^m) (⟨x,hy⟩ : p.rootSet M)
  rw [map_pow,he,one_smul,AlgEquiv.coe_pow] at h
  exact h.symm

private theorem moved {M : Type} [Field M] (j : PowerSeries k →+* M)
    (hj : Function.Injective j) (τ : M ≃+* M) (ζ : k)
    (hτ : ∀ x, τ (j x) = j (PowerSeries.rescale ζ x))
    (x : PowerSeries k) (hx : PowerSeries.coeff 1 x ≠ 0)
    (m : ℕ) (hm : ζ ^ m ≠ 1) : (τ : M → M)^[m] (j x) ≠ j x := by
  have aux (n : ℕ) : (τ : M → M)^[n] (j x) = j (PowerSeries.rescale (ζ^n) x) := by
    induction n with
    | zero => rw [pow_zero,PowerSeries.rescale_one]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hτ, PowerSeries.rescale_rescale, pow_succ]
  rw [aux]
  intro e
  have h := congrArg (PowerSeries.coeff 1) (hj e)
  rw [PowerSeries.coeff_rescale,pow_one] at h
  exact hm (mul_right_cancel₀ hx (h.trans (one_mul _).symm))

private theorem sheet_order (f : K[X]) (hf : 0 < f.natDegree) (u : K →+* k)
    (e m : ℕ) (he : 0 < e) (ζ : k) (hζ : IsPrimitiveRoot ζ e) (hm : ¬ e ∣ m)
    (x : PowerSeries k) (hf₀ : (f.map u).eval₂ PowerSeries.C x = PowerSeries.X ^ e)
    (hx : PowerSeries.coeff 1 x ≠ 0) :
    ∃ g : (f.map (algebraMap K (RatFunc K)) - C RatFunc.X).Gal, g^m ≠ 1 := by
  let L := FractionRing (PowerSeries k)
  let M := AlgebraicClosure L
  let j : PowerSeries k →+* M :=
    (algebraMap L M).comp (algebraMap (PowerSeries k) L)
  have inj : Function.Injective j :=
    (algebraMap L M).injective.comp (IsFractionRing.injective _ _)
  let v : RatFunc K →+* M :=
    IsFractionRing.lift (g := j.comp (parameter u e)) (inj.comp (parameter_inj u he))
  have ve (P : K[X]) : v (algebraMap K[X] (RatFunc K) P) = j (parameter u e P) :=
    IsFractionRing.lift_algebraMap _ P
  have vX : v RatFunc.X = j (PowerSeries.X^e) := by
    rw [← RatFunc.algebraMap_X,ve,parameter_X]
  have vC : v.comp (algebraMap K (RatFunc K)) = j.comp (PowerSeries.C.comp u) := by
    ext a
    change v (RatFunc.C a) = j (PowerSeries.C (u a))
    rw [← RatFunc.algebraMap_C,ve,parameter_C]
  let R := rotate (hζ.ne_zero he.ne')
  let τ := IsAlgClosure.equivOfEquiv M M
    (IsFractionRing.ringEquivOfRingEquiv R : L ≃+* L)
  have trans (s : PowerSeries k) : τ (j s) = j (PowerSeries.rescale ζ s) := by
    unfold j τ
    rw [RingHom.comp_apply,RingHom.comp_apply,IsAlgClosure.equivOfEquiv_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  have fix : ∀ b : RatFunc K, τ (v b) = v b := by
    have a (P : K[X]) : τ (v (algebraMap K[X] (RatFunc K) P)) =
        v (algebraMap K[X] (RatFunc K) P) := by
      rw [ve,trans]
      exact congrArg j (rotate_parameter u (hζ.ne_zero he.ne') hζ.pow_eq_one P)
    intro b
    induction b using RatFunc.induction_on with
    | f p q _ => rw [map_div₀,map_div₀,a,a]
  apply restricted _ v τ fix _ m (moved j inj τ ζ trans x hx m
    (fun hz => hm ((hζ.pow_eq_one_iff_dvd m).mp hz)))
  rw [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,vC,vX,
    mem_roots_sub_C,eval_map,← hom_eval₂,← eval₂_map,hf₀]
  rw [← natDegree_pos_iff_degree_pos,Polynomial.natDegree_map]
  exact hf

theorem polynomial_order (f Q : K[X]) (hf : 0 < f.natDegree) (c : K)
    (e m : ℕ) (he : 0 < e) (he' : (e : K) ≠ 0)
    (h : f = (X-C c)^e * Q) (hc : Q.eval c ≠ 0) (hm : ¬ e ∣ m) :
    ∃ g : (f.map (algebraMap K (RatFunc K)) - C RatFunc.X).Gal, g^m ≠ 1 := by
  let k := AlgebraicClosure K
  let u := algebraMap K k
  have hne : (e : k) ≠ 0 := by rw [← map_natCast u]; exact (_root_.map_ne_zero u).mpr he'
  have : NeZero (e : k) := ⟨hne⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k e
  have h' : f.map u = (X-C (u c))^e * Q.map u := by
    rw [h,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C]
  have hc' : (Q.map u).eval (u c) ≠ 0 := by
    rw [eval_map_apply]; exact (_root_.map_ne_zero u).mpr hc
  obtain ⟨x,hx,dx⟩ := sheet _ _ _ _ he hne h' hc'
  exact sheet_order f hf u e m he ζ hζ hm x hx dx

end Mathieu.LocalTails.Ramified
