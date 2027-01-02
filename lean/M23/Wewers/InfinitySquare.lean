import M23.Wewers.InfinityTower
import M23.Wewers.Tame

/-! Compatibility of the Laurent expansions on the whole affine
coordinate ring of the degree-23 quotient. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open PowerSeries

namespace Infinity
def fracUp (k : Type) [Field k] : Fr k →+* Fr k :=
  fracSub (by decide : 0 < 11) (order_X_pow 11)

theorem fracUp_inc {k : Type} [Field k] (a : PowerSeries k) :
    fracUp k (inc k a) = inc k (up k a) :=
  fracSub_apply _ _ a

end Infinity

namespace Tail.InfinityChart
open Infinity
variable {i : Tail} {k : Type} [Field k] (p : i.InfinityChart k)

private theorem chart_equality (F G : i.Source k →ₐ[k] Fr k)
    (hx : F (i.coeff k Polynomial.X) = G (i.coeff k Polynomial.X))
    (ht : F (i.target k) = G (i.target k)) (hn : F (i.target k) ≠ 0) :
    F = G := by
  have hh : F (i.coeff k (i.H k)) = G (i.coeff k (i.H k)) := by
    rw [coeff,← coordinates _ _ F (i.H k),← coordinates _ _ G (i.H k),hx]
  rw [Tail.target,TailBasis.parameter,map_mul,map_mul] at ht
  rw [Tail.target,TailBasis.parameter,map_mul] at hn
  apply chart_ext _ _ hx
  apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
  exact ht.trans (congrArg (G (i.radical k) * ·) hh.symm)

set_option maxHeartbeats 1200000 in
theorem square (q : PowerSeries k) (f : i.Source k →ₐ[k] Fr k)
    (hx : f (i.coeff k Polynomial.X) = (inc k (X^i.n))⁻¹)
    (ht : f (i.target k) = (inc k q)⁻¹)
    (hr : p.v (p.label.symm 0).val⁻¹ = inc k (up k (X^i.n)))
    (hb : p.base (RatFunc.X⁻¹) = inc k (up k q)) :
    ∃ g : i.GenericPoint k (i.Closure k), i.genericPointEquiv k _ g = p.label.symm 0 ∧
      ∀ x, p.v (g.val x) = fracUp k (f x) := by
  let g := (i.genericPointEquiv k _).symm (p.label.symm 0)
  have hg : i.genericPointEquiv k _ g = p.label.symm 0 := Equiv.apply_symm_apply _ _
  refine ⟨g,hg,?_⟩
  let _ : Algebra k (i.Closure k) := viaBase k (i.Closure k)
  let F : i.Source k →ₐ[k] Fr k :=
    { p.v.comp g.val.toRingHom with
      commutes' := by
        intro a
        change p.v (g.val (algebraMap k _ a)) = inc k (C a)
        rw [g.val.commutes]
        change p.v (algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) a)) = _
        rw [p.extendsBase,RatFunc.algebraMap_eq_C,p.constants] }
  let G : i.Source k →ₐ[k] Fr k :=
    { (fracUp k).comp f.toRingHom with
      commutes' := by
        intro a
        change fracUp k (f (algebraMap k _ a)) = inc k (C a)
        rw [f.commutes]
        change fracUp k (inc k (C a)) = _
        rw [fracUp_inc,up,sub_C] }
  have hX : F (i.coeff k Polynomial.X) = G (i.coeff k Polynomial.X) := by
    change p.v (g.val _) = fracUp k (f _)
    have he : g.val (i.coeff k Polynomial.X) = (p.label.symm 0).val := congrArg Subtype.val hg
    rw [he,hx,map_inv₀,fracUp_inc,← hr,map_inv₀,inv_inv]
  have hT : F (i.target k) = p.base RatFunc.X := by
    change p.v (g.val _) = _
    rw [g.property,p.extendsBase]
  have ht' : F (i.target k) = G (i.target k) := by
    rw [hT]
    change _ = fracUp k (f _)
    rw [ht,map_inv₀,fracUp_inc,← hb,map_inv₀,inv_inv]
  have hn : F (i.target k) ≠ 0 := by
    rw [hT]
    exact (map_ne_zero _).mpr RatFunc.X_ne_zero
  exact fun x => DFunLike.congr_fun (chart_equality F G hX ht' hn) x

end Tail.InfinityChart
end Mathieu.LocalTails
