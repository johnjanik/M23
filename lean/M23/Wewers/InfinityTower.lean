import M23.Wewers.InfinityMoves

/-!
The quotient expansion and the place of the normal closure use the
same target parameter. The map from quotient series to closure series
sends the local variable to its eleventh power.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open PowerSeries

namespace Infinity

def up (k : Type) [Field k] : PowerSeries k →+* PowerSeries k :=
  sub (by decide : 0 < 11) (order_X_pow 11)

theorem up_X (k : Type) [Field k] : up k X = X^11 :=
  sub_X _ _

theorem up_order {k : Type} [Field k] (f : PowerSeries k) : (up k f).order = 11*f.order := by
  unfold up
  rw [sub_order,Nat.cast_ofNat]

end Infinity

namespace Tail.InfinityChart
open Infinity

variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)

theorem tower (U q : PowerSeries k) (hU : constantCoeff U = 1)
    (hu : U^i.n = i.recip (X^i.n)) (hq : q*U = X^23) :
    p.U = up k U ∧ p.base (RatFunc.X⁻¹) = inc k (up k q) ∧
      p.v (p.label.symm 0).val⁻¹ = inc k (up k (X^i.n)) := by
  have ht : up k (X^i.n) = X^i.depth := by rw [map_pow,up_X,← pow_mul,depth]
  have hn : (i.n : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  have e : p.U = up k U := by
    refine unit_root_unique _ _ i.n hn p.hU ?_ ?_
    · have hd : X ∣ U - 1 := X_dvd_iff.mpr (by rw [map_sub,hU,map_one,sub_self])
      have hm := map_dvd (up k) hd
      rw [up_X,map_sub,map_one] at hm
      have he := X_dvd_iff.mp ((dvd_pow_self X (by decide : 11 ≠ 0)).trans hm)
      rwa [map_sub,map_one,sub_eq_zero] at he
    · rw [p.powU,← map_pow,hu,recip_map,ht]
  refine ⟨e,?_,?_⟩
  · have h0 : p.U ≠ 0 := by
      intro h
      exact zero_ne_one ((map_zero constantCoeff).symm.trans ((congrArg constantCoeff h).symm.trans p.hU))
    rw [map_inv₀,p.target,inv_div,div_eq_iff (inc_ne h0),e,← map_mul,← map_mul,hq,
      map_pow (up k),up_X,← pow_mul]
  · rw [p.value,branch,p.zero,mul_zero,add_zero,mul_one,ht]

end Tail.InfinityChart
end Mathieu.LocalTails
