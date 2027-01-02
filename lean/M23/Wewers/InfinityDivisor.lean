import M23.Wewers.InfinityDifferent
import M23.Wewers.InfinityFinite

/-! The Kähler different ideals of the chosen local series charts. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open PowerSeries
open scoped KaehlerDifferential

namespace Infinity

theorem different_power {k : Type} [Field k] {d r : ℕ} {t : PowerSeries k}
    (hd : 0 < d) (ht : t.order = ↑d) (hr : (derivative t).order = ↑r) :
    Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub hd ht).range] =
      (Ideal.span {X} : Ideal (PowerSeries k)) ^ r := by
  rw [different_eq,Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton]
  exact associated_X_pow hr

end Infinity

namespace Tail
open Infinity

variable (i : Tail) (k : Type) [Field k] [CharP k 23]

theorem infinity_different :
    ∃ U q : PowerSeries k, constantCoeff U = 1 ∧ U^i.n = i.recip (X^i.n) ∧
      q * U = X^23 ∧ ∃ hq : q.order = ↑(23 : ℕ),
      Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub (by decide) hq).range] =
        (Ideal.span {X} : Ideal (PowerSeries k)) ^ (22 + 2*i.conductor) := by
  obtain ⟨U,q,hU,hU',hu,hq,hd⟩ := i.infinity_quotient k
  exact ⟨U,q,hU,hU',hu,hq,different_power (d := 23) (by decide) hq hd⟩

theorem finite_different (p : i.CriticalPoint k) :
    ∃ L : i.Source k →ₐ[k] PowerSeries k,
      constantCoeff (L (i.coeff k Polynomial.X)) = p.val.1 ∧
      constantCoeff (L (i.radical k)) = p.val.2 ∧ L (i.D k) = X ∧
      ∃ h : (L (i.target k)).order = ↑(2 : ℕ),
        Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub (by decide) h).range] =
          (Ideal.span {X} : Ideal (PowerSeries k)) := by
  obtain ⟨L,hx,hy,hD,hT,hd⟩ := i.finite_critical_series _ _ p.property.1 p.property.2
  refine ⟨L,hx,hy,hD,hT,?_⟩
  simpa only [pow_one] using different_power (t := L (i.target k)) (d := 2)
    (r := 1) (by decide) hT hd

end Tail
end Mathieu.LocalTails
