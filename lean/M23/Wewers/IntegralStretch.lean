import M23.Wewers.IntegralSpecialCentre

/-! The actual action on the rational central coordinates. Reading a
function from the other end of a centre inverts the scaling factor. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
namespace Marking
open scoped IntermediateField
open Infinity PowerSeries
variable {k : Type} [Field k] {u : k}

private theorem transcendental_scale (hu : u ≠ 0) :
    Transcendental k (RatFunc.C u * RatFunc.X : RatFunc k) := by
  intro ha
  have h : IsAlgebraic k (RatFunc.C u⁻¹) := isAlgebraic_algebraMap _
  have hm := h.mul ha
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul] at hm
  exact RatFunc.transcendental_X hm

def stretch (hu : u ≠ 0) : RatFunc k →ₐ[k] RatFunc k :=
  (k⟮RatFunc.C u * RatFunc.X⟯).val.comp
    (RatFunc.algEquivOfTranscendental _ (transcendental_scale hu)).toAlgHom

theorem stretch_X (hu : u ≠ 0) :
    stretch hu RatFunc.X = RatFunc.C u * RatFunc.X :=
  RatFunc.algEquivOfTranscendental_X _ (transcendental_scale hu)

theorem invert_stretch {w : k} (hu : u ≠ 0) (hw : w ≠ 0) (h : u*w = 1)
    (x : RatFunc k) : invert k (stretch hu x) = stretch hw (invert k x) := by
  have e : (invert k).toAlgHom.comp (stretch hu) = (stretch hw).comp (invert k).toAlgHom := by
    apply function_ext
    change invert k (stretch hu RatFunc.X) = stretch hw (invert k RatFunc.X)
    rw [stretch_X,map_mul,invert_X,map_inv₀,stretch_X,mul_inv,← map_inv₀,
      show invert k (RatFunc.C u) = RatFunc.C u from (invert k).commutes u,
      inv_eq_of_mul_eq_one_left h]
  exact DFunLike.congr_fun e x

theorem stretch_series (hu : u ≠ 0) (x : RatFunc k)
    (hx : x ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)})
    (y : PowerSeries k) (e : atZero k x = inc k y) :
    atZero k (stretch hu x) = inc k (rescale u y) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f,hf⟩ := hx
  change Polynomial.aeval RatFunc.X f = x at hf
  rw [RatFunc.aeval_X_left_eq_algebraMap] at hf
  subst x
  have ey : (↑f : PowerSeries k) = y := inc_inj k ((atZero_poly f).symm.trans e)
  rw [← ey]
  have en : (atZero k).comp ((stretch hu).toRingHom.comp (algebraMap (Polynomial k) _)) =
      (inc k).comp ((rescale u).comp (Polynomial.coeToPowerSeries.ringHom (R := k))) := by
    apply Polynomial.ringHom_ext
    · intro a
      change atZero k (stretch hu (algebraMap (Polynomial k) _ (Polynomial.C a))) =
        inc k (rescale u (↑(Polynomial.C a : Polynomial k)))
      rw [RatFunc.algebraMap_C,Polynomial.coe_C,
        show stretch hu (RatFunc.C a) = RatFunc.C a from (stretch hu).commutes a,atZero_C]
      apply congrArg (inc k)
      apply PowerSeries.ext
      intro n
      rw [coeff_rescale,coeff_C]
      split
      · subst n; rw [pow_zero,one_mul]
      · rw [mul_zero]
    · change atZero k (stretch hu (algebraMap (Polynomial k) _ Polynomial.X)) =
        inc k (rescale u (↑(Polynomial.X : Polynomial k)))
      rw [RatFunc.algebraMap_X,stretch_X,map_mul,atZero_C,atZero_X,Polynomial.coe_X,rescale_X,map_mul]
  exact DFunLike.congr_fun en f

end Marking
namespace Tail.InfinityChart
open Marking Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

theorem Aligned.nonzero (h : p.Aligned P H F) (x : inertia) : h.markedCharacter x ≠ 0 := by
  intro e
  have a := (p.character_spec (h.pull x)).1
  change h.markedCharacter x ^ 11 = 1 at a
  rw [e,zero_pow (by decide : 11 ≠ 0)] at a
  exact zero_ne_one a

theorem Aligned.coordinate (h : p.Aligned P H F) (x : inertia) (b : M23) (z : p.chart F) :
    (z.val.1 (b*x.val)).val = stretch (h.nonzero x) (z.val.1 b).val := by
  obtain ⟨y,hy⟩ := z.property
  have e := y.val.property b (h.pull x)
  rw [h.pull_val,F.apply_symm_apply] at e
  apply (atZero k).injective
  rw [stretch_series _ _ (z.val.1 b).property _ (hy b).1,(hy (b*x.val)).1,e]
  change inc k (PowerSeries.rescale (p.character (h.pull x)⁻¹⁻¹) _) = _
  rw [inv_inv];rfl

end Tail.InfinityChart
end Mathieu.LocalTails
