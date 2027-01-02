import M23.Wewers.IntegralNodeLevels

/-! Identify the actual completion at the closed node with the limit of
the quadratic neighbourhoods, with its two coordinate functions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open AdicCompletion

variable {A : Type} [CommRing A] {I J : Ideal A}

private theorem powers {r : ℕ} (h : I ^ r ≤ J) (n : ℕ) : I ^ (r*n) ≤ J ^ n := by
  rw [pow_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih h

private theorem compare {r : ℕ} (h : I ^ r ≤ J) :
    ∃ f : AdicCompletion I A →+* AdicCompletion J A,
      ∀ (n : ℕ) x, evalₐ J n (f x) =
        Ideal.Quotient.factor (powers h n) (evalₐ I (r*n) x) := by
  let g (n : ℕ) := (Ideal.Quotient.factor (powers h n)).comp (evalₐ I (r*n)).toRingHom
  have eq : ∀ {m n : ℕ} (hmn : m ≤ n), (Ideal.Quotient.factorPow J hmn).comp (g n) = g m := by
    intro m n hmn
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := mk_surjective I A x
    change Ideal.Quotient.factorPow J hmn
      (Ideal.Quotient.factor (powers h n) (evalₐ I (r*n) (mk I A a))) =
        Ideal.Quotient.factor (powers h m) (evalₐ I (r*m) (mk I A a))
    rw [evalₐ_mk,evalₐ_mk]
    exact congrArg (Ideal.Quotient.factor (powers h m))
      (AdicCompletion.Ideal.mk_eq_mk I (Nat.mul_le_mul_left r hmn) a)
  exact ⟨liftRingHom J g eq,evalₐ_liftRingHom J g eq⟩

private theorem same_limit (h : I ^ 2 ≤ J) (u : J ≤ I) :
    ∃ e : AdicCompletion I A ≃+* AdicCompletion J A,
      ∀ x, e (of I A x) = of J A x := by
  obtain ⟨f,hf⟩ := compare h
  obtain ⟨g,hg⟩ := compare (show J^1 ≤ I by rwa [pow_one])
  have l : g.comp f = RingHom.id _ := by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro n
    obtain ⟨a,rfl⟩ := mk_surjective I A x
    rw [RingHom.comp_apply,RingHom.id_apply,hg,hf,evalₐ_mk,evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I (show n ≤ 2*(1*n) by omega) a
  have r : f.comp g = RingHom.id _ := by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro n
    obtain ⟨a,rfl⟩ := mk_surjective J A x
    rw [RingHom.comp_apply,RingHom.id_apply,hf,hg,evalₐ_mk,evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk J (show n ≤ 1*(2*n) by omega) a
  refine ⟨RingEquiv.ofRingHom f g r l,fun x => ?_⟩
  apply ext_evalₐ
  intro n
  change evalₐ J n (f (of I A x)) = _
  rw [hf,evalₐ_of,evalₐ_of]
  rfl

open Polynomial
variable {R : Type} [CommRing R] [IsLocalRing R] (c : R) (hc : ¬ IsUnit c)

theorem completed :
    ∃ e : Hat c hc ≃+* AdicCompletion (thick c) (Chart c),
      (∀ x, e (of (nodeIdeal c hc) (Chart c) x) = of (thick c) (Chart c) x) ∧
      ∀ n : ℕ, ∃ a : (Chart c ⧸ thick c ^ n) ≃+*
        AdjoinRoot ((relation c).map (Ideal.Quotient.mk (baseIdeal R ^ n))),
      ∀ g, a (evalₐ (thick c) n (e (of _ _ (AdjoinRoot.mk (relation c) g)))) =
        AdjoinRoot.mk _ (g.map (Ideal.Quotient.mk (baseIdeal R ^ n))) := by
  obtain ⟨h,u⟩ := cofinal c hc
  obtain ⟨e,he⟩ := same_limit h u
  refine ⟨e,he,fun n => ?_⟩
  obtain ⟨a,ha⟩ := layer c n
  refine ⟨a,fun g => ?_⟩
  rw [he,evalₐ_of,ha]

end Mathieu.LocalTails.IntegralNode
