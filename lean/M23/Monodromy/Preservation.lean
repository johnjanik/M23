import M23.Monodromy.Points
import M23.Monodromy.Verify
import M23.Monodromy.Division
import M23.Wewers.CentreAction
import M23.Wewers.PolynomialOrder
import M23.Wewers.PolynomialRecognition

/-!
Interpret the four concrete marked fibres. The finite check is an explicit
premise here, so this module can be audited without trusting its evaluator.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Marked M23.Kit

variable (i : Tail) (K : Type) [Field K] [CharP K 23]

theorem centre_unit : (i.centreValue : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K 23]
  cases i <;> decide

theorem marked_centre (u : K) (hu : u^5 = u+2) :
    ∃ S : Series.Centre K, S.P = i.prodQ K ∧ S.t = X+C (i.centreValue : K) ∧
      ∀ j, S.a j = value u (i.centrePoint j) := by
  obtain ⟨p,d⟩ := i.prod_monic K
  refine ⟨⟨i.prodQ K, d, p, X+C (i.centreValue : K), ?_, fun j => value u (i.centrePoint j),
    i.centre_separate u hu, ?_, ?_⟩, rfl, rfl, fun _ => rfl⟩
  · rw [natDegree_X_add_C]
  · intro j
    simpa using i.centre_root u hu j
  · intro j he
    have hh := i.centre_root u hu j
    obtain ⟨g,hg⟩ := i.factor_poly K
    rw [hg,eval_mul,he,mul_zero] at hh
    exact i.centre_unit K hh.symm

variable [IsAlgClosed K]

theorem polynomial_preserves_of_check (h : i.momentCheck = true) :
    ∃ e : i.PolySheets K ≃ Fin 23, ∀ σ, respectsFive (i.polyPermutation K e σ) := by
  obtain ⟨u,hu⟩ := Marked.root_exists K
  obtain ⟨S,hp,ht,hs⟩ := i.marked_centre K u hu
  have unit : ∀ n : Nat, n < 10 → (i.centreValue : K)*(n+1 : K) ≠ 0 := by
    intro n hn
    apply mul_ne_zero (i.centre_unit K)
    rw [← Nat.cast_succ,Ne,CharP.cast_eq_zero_iff K 23]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have pass := Marked.pass_of_check u hu i.centrePoint i.centreValue
    i.remainderMatrix i.quotientMatrix h S hs unit (i.slot S hp ht)
  exact i.centre_preserves S hp _ ht pass

theorem polynomial_recognized_of_check (h : i.momentCheck = true) : i.Recognized K :=
  i.polyRecognized K (i.polynomial_preserves_of_check K h) (i.polynomial_order K)

end Mathieu.LocalTails.Tail
