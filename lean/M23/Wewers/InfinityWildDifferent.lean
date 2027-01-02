import M23.Wewers.InfinityTower
import M23.Wewers.InfinityDivisor

/-!
The Kähler different in the degree-253 tower. In the chart of the
normal closure, pulling back the quotient differential multiplies its
order by 11. The derivative of the eleventh-power substitution adds 10.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries
open scoped KaehlerDifferential

variable {k : Type} [Field k]

private theorem up_chain (q : PowerSeries k) :
    derivative (up k q) = up k (derivative q) * derivative (X^11) := by
  have h := sub_has (by decide : 0 < 11) (order_X_pow (R := k) 11)
  have eq (b : PowerSeries k) : up k b = b.subst (X^11) :=
    congrFun (coe_substAlgHom h) b
  rw [eq,eq,derivative_subst h]

variable [CharP k 23]

private theorem tame_order : (derivative (X^11 : PowerSeries k)).order = ↑(10 : ℕ) := by
  have hu : IsUnit (C ((11 : ℕ) : k)) := by
    rw [isUnit_iff_constantCoeff,constantCoeff_C,isUnit_iff_ne_zero,
      Ne,CharP.cast_eq_zero_iff k 23]
    decide
  rw [derivative_X_pow,order_mul,order_zero_of_isUnit hu,zero_add,order_X_pow]

theorem tame_different (k : Type) [Field k] [CharP k 23] :
    Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(up k).range] =
      (Ideal.span {X} : Ideal (PowerSeries k)) ^ 10 :=
  different_power (by decide : 0 < 11) (order_X_pow 11) tame_order

theorem up_different (q : PowerSeries k) {s : ℕ} (hq : q.order = ↑(23 : ℕ))
    (hd : (derivative q).order = ↑(22+2*s : ℕ)) :
    (derivative (up k q)).order = ↑(252+22*s : ℕ) ∧
      ∃ ha : (up k q).order = ↑(253 : ℕ),
        Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub (by decide) ha).range] =
          (Ideal.span {X} : Ideal (PowerSeries k)) ^ (252 + 22*s) := by
  have ha : (up k q).order = ↑(253 : ℕ) := by
    rw [up_order,hq]
    norm_num
  have e : (derivative (up k q)).order = ↑(252+22*s : ℕ) := by
    rw [up_chain,order_mul,up_order,hd,tame_order]
    push_cast
    ring
  exact ⟨e,ha,different_power (by decide) ha e⟩

end Mathieu.LocalTails.Infinity
