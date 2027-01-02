import M23.Wewers.InfinityParameter
import M23.Wewers.InfinityRecip

/-!
The local expansion x = X^{-n}, T = U/X^23 uses the n-th root
U ≡ 1 of the reciprocal equation. The derivative of q = 1/T has
order 36, 38, 50 and 52 on the four quotient charts respectively.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open PowerSeries

theorem infinity_quotient (i : Tail) (k : Type) [Field k] [CharP k 23] :
    ∃ U q : PowerSeries k, constantCoeff U = 1 ∧ U ^ i.n = i.recip (X ^ i.n) ∧
      q * U = X^23 ∧ q.order = 23 ∧
      (derivative q).order = ↑(22 + 2 * i.conductor : ℕ) := by
  have hn : (i.n : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  have hd : ((2 * i.conductor : ℕ) : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  have hx : constantCoeff (X ^ i.n : PowerSeries k) = 0 := by
    rw [map_pow,constantCoeff_X,zero_pow (by cases i <;> decide : i.n ≠ 0)]
  obtain ⟨U,hU,hu⟩ := Ramified.root_one _ (i.recip_const _ hx) i.n hn
  let q := X^23 * U⁻¹
  have hq : q * U = X^23 := by
    rw [show q = _ from rfl,mul_assoc,PowerSeries.inv_mul_cancel _ (ne_zero_of_eq_one hU),mul_one]
  refine ⟨U,q,hU,hu,hq, Ramified.parameter_order U (i.rest (X ^ i.n)) q hU ?_ _ _ hn hd ?_ hq⟩
  · rw [rest_map,hx]
    exact i.rest_zero k
  · rw [hu,recip,← pow_mul,gap_n]

end Mathieu.LocalTails.Tail
