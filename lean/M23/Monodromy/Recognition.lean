import M23.Monodromy.Preservation
import M23.Wewers.ActionWitness
import M23.Wewers.PowerBaseChange

/-! Recognition and a specified involution on the lifted sheets. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open M23.Kit

variable (i : Tail) (K : Type) [Field K] [CharP K 23]

theorem lift_involution_of_witness (h : i.ActionWitness K) :
    ∃ (e : i.Sheets K ≃ Fin 23) (g : i.LiftField K ≃ₐ[i.LiftBase K] i.LiftField K),
      orderOf g = 2 ∧ g^253 ≠ 1 ∧
      ∀ s : i.Sheets K, g (i.includeW K (i.sheet K s)) =
        i.includeW K (i.sheet K (e.symm (g₁ (e s)))) := by
  obtain ⟨e,_,_,_,E,hE⟩ := h
  let a : M23 := ⟨g₁,g₁_mem⟩
  have sq : a^2 = 1 := Subtype.ext (show g₁^2 = 1 by rw [pow_two,g₁_mul_self])
  have ne : a ≠ 1 := by
    intro he
    exact (by decide +kernel : g₁ 0 ≠ (1 : P23) 0) (congrArg (fun g : M23 => g.val 0) he)
  have two : orderOf (E a) = 2 := by
    apply orderOf_eq_prime
    · rw [← map_pow,sq,map_one]
    · exact fun he => ne (E.injective (he.trans (map_one E).symm))
  refine ⟨e,E a,two,?_,hE a⟩
  rw [Ne,← orderOf_dvd_iff_pow_eq_one,two]
  decide

variable [IsAlgClosed K]

theorem order_of_check (h : i.momentCheck = true) :
    ∃ g : (i.eliminant K).Gal, orderOf g = 5 ∧ g^253 ≠ 1 := by
  obtain ⟨g,hg⟩ := i.power_order K (i.polynomial_recognized_of_check K h)
  refine ⟨g,hg,?_⟩
  rw [Ne,← orderOf_dvd_iff_pow_eq_one,hg]
  decide

theorem action_of_check (h : i.momentCheck = true) : i.ActionWitness K := by
  obtain ⟨g,_,hg⟩ := i.order_of_check K h
  exact i.actionWitness_of_criteria K (i.power_preserves K
    (i.polynomial_preserves_of_check K h)) ⟨g,hg⟩

end Mathieu.LocalTails.Tail
