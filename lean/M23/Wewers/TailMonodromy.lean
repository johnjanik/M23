import M23.Wewers.WittClosure

/-!
Apply the existing recognition criterion to the actual generic action.
A labelling exists by counting roots. Preservation of the five-set
relation must hold for that same labelling. A 23-cycle alone cannot
give the order witness here, since 23 divides 253.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open M23.Kit WittBase

variable (i : Tail) (K : Type) [Field K]

variable [CharP K 23] in
def labels : i.Sheets K ≃ Fin 23 := Fintype.equivFinOfCardEq (i.generic_sheets K)

variable (e : i.Sheets K ≃ Fin 23)

def permutation : (i.eliminant K).Gal →* P23 :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)

theorem permutation_apply (σ : (i.eliminant K).Gal) (s : i.Sheets K) :
    i.permutation K e σ (e s) = e (σ • s) := by
  change e (σ • e.symm (e s)) = _
  rw [e.symm_apply_apply]

theorem permutation_injective : Function.Injective (i.permutation K e) :=
  e.permCongrHom.injective.comp (i.generic_action K).2

theorem permutation_transitive :
    ∀ x : Fin 23, ∃ σ ∈ (i.permutation K e).range, σ 0 = x := by
  have := (i.generic_action K).1
  intro x
  obtain ⟨g,h⟩ := MulAction.exists_smul_eq (i.eliminant K).Gal (e.symm 0) (e.symm x)
  refine ⟨_,⟨g,rfl⟩,?_⟩
  simpa only [h,e.apply_symm_apply] using i.permutation_apply K e g (e.symm 0)

theorem recognize
    (pres : ∀ g, respectsFive (i.permutation K e g))
    (order : ∃ g : (i.eliminant K).Gal, g^253 ≠ 1) :
    (i.permutation K e).range = M23 := by
  obtain ⟨g,hg⟩ := order
  apply monodromy _ (i.permutation_transitive K e)
    (show i.permutation K e g ∈ (i.permutation K e).range from ⟨g,rfl⟩)
  · rwa [← map_pow, ← (i.permutation K e).map_one, (i.permutation_injective K e).ne_iff]
  · rintro _ ⟨σ,rfl⟩
    exact pres σ

variable [CharP K 23]

/-- The same labels would give a marked action in characteristic zero.
Neither the five-set test nor the order witness is postulated globally. -/
theorem recognize_lift
    (pres : ∀ g, respectsFive (i.permutation K e g))
    (order : ∃ g : (i.eliminant K).Gal, g^253 ≠ 1) :
    ∃ E : M23 ≃* (i.LiftField K ≃ₐ[i.LiftBase K] i.LiftField K),
    ∀ (σ : M23) (s : i.Sheets K), E σ (i.includeW K (i.sheet K s)) =
      i.includeW K (i.sheet K (e.symm (σ.val (e s)))) := by
  let f := (MonoidHom.ofInjective (i.permutation_injective K e)).trans
    (MulEquiv.subgroupCongr (i.recognize K e pres order))
  obtain ⟨_,_,a,ha⟩ := i.lifted_galois K
  refine ⟨f.symm.trans a,?_⟩
  intro σ s
  obtain ⟨g,rfl⟩ := f.surjective σ
  rw [MulEquiv.trans_apply, f.symm_apply_apply,ha]
  change _ = i.includeW K (i.sheet K (e.symm (i.permutation K e g (e s))))
  rw [i.permutation_apply,e.symm_apply_apply]

end Mathieu.LocalTails.Tail
