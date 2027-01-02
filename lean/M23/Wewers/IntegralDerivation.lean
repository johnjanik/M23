import M23.Wewers.CentralCover
import Mathlib.Algebra.Polynomial.Derivative

/-! A concrete derivation for evaluating the central differential
on the rational function field, with no supplied derivation hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {k : Type} [Field k]
local notation "F" => RatFunc k
local notation "ι" => algebraMap k[X] (RatFunc k)

private def diff (x : F) := (ι (derivative x.num) - x * ι (derivative x.denom)) / ι x.denom

private theorem presentation (x : F) : ι x.num = x * ι x.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom

private theorem diff_spec (x : F) : ι (derivative x.num) =
    diff x * ι x.denom + x * ι (derivative x.denom) := by
  rw [diff,div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero),sub_add_cancel]

private theorem diff_unique (x d : F) (a b : k[X]) (hb : b ≠ 0)
    (h : ι a = x * ι b) (hd : ι (derivative a) = d * ι b + x * ι (derivative b)) : diff x = d := by
  have eq : a*x.denom = x.num*b := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul,map_mul,h,presentation]
    ring
  have e := congrArg (fun p => ι (derivative p)) eq
  simp only [derivative_mul,map_add,map_mul,hd,h,presentation x,diff_spec x] at e
  apply mul_right_cancel₀ (mul_ne_zero (RatFunc.algebraMap_ne_zero hb)
    (RatFunc.algebraMap_ne_zero x.denom_ne_zero))
  linear_combination -e

private theorem diff_mul (x y : F) : diff (x*y) = x*diff y + y*diff x := by
  apply diff_unique _ _ (x.num*y.num) (x.denom*y.denom) (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)
  · rw [map_mul,map_mul,presentation,presentation];ring
  · simp only [derivative_mul,map_mul,map_add,diff_spec,presentation]
    ring

private theorem diff_poly (a : k[X]) : diff (ι a) = ι (derivative a) := by
  apply diff_unique _ _ a 1 one_ne_zero <;> simp

def coordinateDerivative (k : Type) [Field k] : Derivation k (RatFunc k) (RatFunc k) where
  toFun := diff
  map_add' x y := by
    apply diff_unique _ _ (x.num*y.denom + y.num*x.denom) (x.denom*y.denom)
      (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)
    · simp only [map_add,map_mul,presentation];ring
    · simp only [map_add,derivative_mul,map_mul,diff_spec,presentation];ring
  map_smul' a x := by
    change diff (a • x) = a • diff x
    rw [Algebra.smul_def,Algebra.smul_def,diff_mul]
    have e : diff (algebraMap k (RatFunc k) a) = 0 := by
      change diff (RatFunc.C a) = _
      rw [← RatFunc.algebraMap_C,diff_poly,derivative_C,map_zero]
    rw [e,mul_zero,add_zero]
  map_one_eq_zero' := by
    change diff (1 : RatFunc k) = 0
    simpa using diff_poly (1 : k[X])
  leibniz' := diff_mul

theorem coordinate_X : coordinateDerivative k RatFunc.X = 1 := by
  change diff (RatFunc.X : F) = 1
  rw [← RatFunc.algebraMap_X,diff_poly,derivative_X,map_one]

theorem coordinate_C (a : k) : coordinateDerivative k (RatFunc.C a) = 0 := by
  change diff (RatFunc.C a) = 0
  rw [← RatFunc.algebraMap_C,diff_poly,derivative_C,map_zero]

end Mathieu.LocalTails.Central
