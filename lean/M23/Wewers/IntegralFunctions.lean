import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! The two coordinates on the central projective line differ by
reciprocation. The degree-253 map respects this transition on the
entire rational function field, with all constants fixed. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open scoped IntermediateField

theorem function_ext {k L : Type} [Field k] [Field L] [Algebra k L]
    {f g : RatFunc k →ₐ[k] L} (h : f RatFunc.X = g RatFunc.X) : f = g := by
  have he : f.comp (Polynomial.aeval RatFunc.X) = g.comp (Polynomial.aeval RatFunc.X) :=
    Polynomial.algHom_ext (by simpa only [AlgHom.comp_apply,Polynomial.aeval_X] using h)
  have hp (p : Polynomial k) :
      f (algebraMap (Polynomial k) _ p) = g (algebraMap (Polynomial k) _ p) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact DFunLike.congr_fun he p
  apply AlgHom.ext
  intro x
  rw [← RatFunc.num_div_denom x,map_div₀,map_div₀,hp,hp]

variable (k : Type) [Field k]

private theorem transcendental_inv : Transcendental k (RatFunc.X : RatFunc k)⁻¹ :=
  fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

private def reciprocal : RatFunc k →ₐ[k] RatFunc k :=
  (k⟮(RatFunc.X : RatFunc k)⁻¹⟯).val.comp
    (RatFunc.algEquivOfTranscendental _ (transcendental_inv k)).toAlgHom

private theorem reciprocal_X : reciprocal k RatFunc.X = RatFunc.X⁻¹ :=
  RatFunc.algEquivOfTranscendental_X _ (transcendental_inv k)

private theorem reciprocal_comp :
    (reciprocal k).comp (reciprocal k) = AlgHom.id _ _ := by
  apply function_ext
  rw [AlgHom.comp_apply,reciprocal_X,map_inv₀,reciprocal_X,inv_inv]
  rfl

def invert : RatFunc k ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofAlgHom _ _ (reciprocal_comp k) (reciprocal_comp k)

theorem invert_X : invert k RatFunc.X = RatFunc.X⁻¹ := reciprocal_X k

def power : RatFunc k →ₐ[k] RatFunc k :=
  (k⟮(RatFunc.X : RatFunc k)^253⟯).val.comp
    (RatFunc.algEquivOfTranscendental ((RatFunc.X : RatFunc k)^253)
      (RatFunc.transcendental_X.pow (by decide))).toAlgHom

theorem power_X : power k RatFunc.X = RatFunc.X^253 :=
  RatFunc.algEquivOfTranscendental_X _ (RatFunc.transcendental_X.pow (by decide))

variable {k}

theorem invert_involutive (x : RatFunc k) : invert k (invert k x) = x :=
  DFunLike.congr_fun (reciprocal_comp k) x

theorem invert_power (x : RatFunc k) : invert k (power k x) = power k (invert k x) := by
  have e : (invert k).toAlgHom.comp (power k) = (power k).comp (invert k).toAlgHom := by
    apply function_ext
    change invert k (power k RatFunc.X) = power k (invert k RatFunc.X)
    rw [power_X,map_pow,invert_X,map_inv₀,power_X,inv_pow]
  exact DFunLike.congr_fun e x

end Mathieu.LocalTails.Marking
