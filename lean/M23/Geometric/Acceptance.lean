import M23.Geometric.NegativeControl

/-!
Acceptance at a fixed prime over 23 on the ordered model. Check the marked
values and the action on all seven lifts. Keep PatchData general so the
four-cycle remains a regression test for the extra arithmetic condition.
-/
set_option autoImplicit false
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu.LocalTails

/-- An executable square test on the seven points in any chosen order. -/
def squareTest (p : Equiv.Perm (Fin 7)) : Bool :=
  decide (∀ j, p (p j) = j)

theorem squareTest_correct (a : Fin 7 ≃ Points) (p : Equiv.Perm (Fin 7)) :
    squareTest p = true ↔ ∀ x, a.permCongr p (a.permCongr p x) = x := by
  have eval (j) : a.permCongr p (a.permCongr p (a j)) = a (p (p j)) := by
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  rw [squareTest, decide_eq_true_eq]
  constructor
  · intro h x
    obtain ⟨j,rfl⟩ := a.surjective x
    rw [eval,h]
  · intro h j
    exact a.injective ((eval j).symm.trans (h (a j)))

/-- Accept both genuine Frobenius lifts and reject both order-four lifts. -/
theorem test_lifts :
    squareTest F = true ∧ squareTest (I * F) = true ∧
    squareTest wrong = false ∧ squareTest (I * wrong) = false := by decide

/-- Even the full orbit relation and the joint fixed set miss the twist. -/
theorem twist_effect (a : Fin 7 ≃ Points) :
    (∀ x, (twisted a).frob ((twisted a).frob x) = (twisted a).inertia x) ∧
    (∀ x, ((orderedPatch a).inertia x = x ∧ (orderedPatch a).frob x = x) ↔
      ((twisted a).inertia x = x ∧ (twisted a).frob x = x)) ∧
    (∀ x y, sameOrbit (orderedPatch a) x y ↔ sameOrbit (twisted a) x y) := by
  have act (p : Equiv.Perm (Fin 7)) (j) : a.permCongr p (a j) = a (p j) := by
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨j,rfl⟩ := a.surjective x
    change a.permCongr wrong (a.permCongr wrong (a j)) = a.permCongr I (a j)
    rw [act,act,act,show ∀ k, wrong (wrong k) = I k by decide]
  · intro x
    obtain ⟨j,rfl⟩ := a.surjective x
    change (a.permCongr I (a j) = a j ∧ a.permCongr F (a j) = a j) ↔
      (a.permCongr I (a j) = a j ∧ a.permCongr wrong (a j) = a j)
    simp only [act,a.injective.eq_iff]
    exact (show ∀ k, (I k = k ∧ F k = k) ↔ (I k = k ∧ wrong k = k) by decide) j
  · intro x y
    obtain ⟨j,hx⟩ := (exhaust (orderedPatch a)).2.2.2.2.2 x
    exact (local_orbit (orderedPatch a) hx y).trans
      (local_orbit (twisted a) (j:=j) hx y).symm

section
variable {K : Type*} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} {π i : 𝓞 K}
variable (R : Realization Q π i) (e : Pt K ≃ Points) (D : PatchData)

/-- Use the given labelling and the same prime and coordinate choices throughout. -/
def MarkedAgreement : Prop :=
  letI := R.isMax
  letI := Ideal.Quotient.field Q
  ∀ j t, Marked Q π (e.symm (D.patch j t)) (location (zeta (Ideal.Quotient.mk Q i)) j)

/-- The square condition applies to points, including each lift of a double position. -/
def Accepted : Prop :=
  MarkedAgreement R e D ∧ ∀ x, D.frob (D.frob x) = x

theorem accepted_iff [Q.LiesOver (span {(23:ℤ)})] (hp : π^4 = -23) (hi : i^2 = -1) :
    Accepted R e D ↔ MarkedAgreement R e D ∧ Nonempty (AtPlace Q π D e) := by
  exact ⟨fun h => ⟨h.1,(existing_patch_iff R e hp hi D h.1).mpr h.2⟩,
    fun h => ⟨h.1,(existing_patch_iff R e hp hi D h.1).mp h.2⟩⟩
end

/-- At one prime with one labelling, test two records sharing all the
marked choices and inertia. The second fails exactly the new condition. -/
theorem acceptance_regression :
    ∃ (q : Ideal (𝓞 N)) (π i : 𝓞 N) (d : Realization q π i) (e : Pt N ≃ Points)
      (bad : PatchData), q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧ i^2 = -1 ∧
      bad.toPatchCore = (d.patch e).toPatchCore ∧ bad.inertia = (d.patch e).inertia ∧
      Accepted d e (d.patch e) ∧ Nonempty (AtPlace q π (d.patch e) e) ∧
      MarkedAgreement d e bad ∧ ¬ Accepted d e bad ∧ ¬ Nonempty (AtPlace q π bad e) := by
  obtain ⟨q,π,i,d,e,bad,hq,h23,hp,hi,good,core,inert,marked,impossible⟩ := negative_control
  have hm : MarkedAgreement d e bad := marked
  have positive : MarkedAgreement d e (d.patch e) := by
    intro j t
    have eq : bad.patch j t = (d.patch e).patch j t :=
      congrArg (fun c : PatchCore => c.patch j t) core
    rw [← eq]
    exact hm j t
  have reject : ¬ Accepted d e bad :=
    fun h => impossible ((accepted_iff d e bad hp hi).mp h).2
  exact ⟨q,π,i,d,e,bad,hq,h23,hp,hi,core,inert,⟨positive,d.square e⟩,good,hm,
    reject,impossible⟩

end M23Audit.Chart
