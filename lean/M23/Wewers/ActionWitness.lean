import M23.Wewers.TailMonodromy

/-!
Once the generic image has been computed, the preimage of the specified
generator g₁ is an involution. Its labels also mark the Witt lift. The
image calculation itself must be supplied independently.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open M23.Kit

variable (i : Tail) (K : Type) [Field K]

theorem involution_of_range (e : i.Sheets K ≃ Fin 23)
    (he : (i.permutation K e).range = M23) :
    ∃ g : (i.eliminant K).Gal, i.permutation K e g = g₁ ∧ orderOf g = 2 ∧ g^253 ≠ 1 := by
  have mem : g₁ ∈ (i.permutation K e).range := he.symm ▸ g₁_mem
  obtain ⟨g,hg⟩ := mem
  have sq : g^2 = 1 := by
    apply i.permutation_injective K e
    rw [map_pow,hg,pow_two,g₁_mul_self,map_one]
  have ne : g ≠ 1 := by
    intro h
    rw [h,map_one] at hg
    exact (by decide +kernel : (1 : P23) 0 ≠ g₁ 0) (congrArg (fun f : P23 => f 0) hg)
  have two : orderOf g = 2 := orderOf_eq_prime sq ne
  refine ⟨g,hg,two,?_⟩
  rw [Ne,← orderOf_dvd_iff_pow_eq_one,two]
  decide

variable [CharP K 23]

/-- A common labelling on the generic cover and on its characteristic-zero lift. -/
def ActionWitness : Prop :=
  ∃ e : i.Sheets K ≃ Fin 23,
    (i.permutation K e).range = M23 ∧
    (∀ g, respectsFive (i.permutation K e g)) ∧
    (∃ g : (i.eliminant K).Gal, i.permutation K e g = g₁ ∧ orderOf g = 2 ∧ g^253 ≠ 1) ∧
    ∃ E : M23 ≃* (i.LiftField K ≃ₐ[i.LiftBase K] i.LiftField K),
      ∀ (σ : M23) (s : i.Sheets K), E σ (i.includeW K (i.sheet K s)) =
        i.includeW K (i.sheet K (e.symm (σ.val (e s))))

theorem actionWitness_of_criteria
    (pres : ∃ e : i.Sheets K ≃ Fin 23, ∀ σ, respectsFive (i.permutation K e σ))
    (order : ∃ g : (i.eliminant K).Gal, g^253 ≠ 1) :
    i.ActionWitness K := by
  obtain ⟨e,hp⟩ := pres
  have he := i.recognize K e hp order
  exact ⟨e,he,hp,i.involution_of_range K e he,i.recognize_lift K e hp order⟩

end Mathieu.LocalTails.Tail
