import M23.Monodromy.Recognition
import M23.Monodromy.Evaluation
import M23.Wewers.TwoTails

/-!
Specialization of the kernel proofs to the four checked rows. No
choice of labels, permutation hypothesis or order witness is required
from the caller. The lift is over the fraction field of the Witt vectors
of the perfected generic base, as in Wewers.TailMonodromy.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Central IsLocalRing M23.Kit

variable (i : Tail) (K : Type) [Field K] [CharP K 23] [IsAlgClosed K]

theorem five_preserved :
    ∃ e : i.Sheets K ≃ Fin 23, ∀ g, respectsFive (i.permutation K e g) :=
  i.power_preserves K (i.polynomial_preserves_of_check K i.checked)

theorem generic_order :
    ∃ g : (i.eliminant K).Gal, orderOf g = 5 ∧ g^253 ≠ 1 :=
  i.order_of_check K i.checked

/-- One labelling for the generic permutation representation, the
preimage of the specified involution g₁ and the equivariant Witt lift. -/
theorem lifted_action : i.ActionWitness K :=
  i.action_of_check K i.checked

theorem lifted_involution :
    ∃ (e : i.Sheets K ≃ Fin 23) (g : i.LiftField K ≃ₐ[i.LiftBase K] i.LiftField K),
      orderOf g = 2 ∧ g^253 ≠ 1 ∧
      ∀ s : i.Sheets K, g (i.includeW K (i.sheet K s)) =
        i.includeW K (i.sheet K (e.symm (g₁ (e s)))) :=
  i.lift_involution_of_witness K (i.lifted_action K)

/-- Both actions use the geometric residue field of the same marked
central model. This does not identify the boundary algebras. -/
theorem two_tail_actions :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (_ : IsLocalRing A)
      (_ : CharP (ResidueField A) 23), ∃ a b u : A,
        GeometricData (algebraMap A (FractionRing A)) (residueClosure A) a b u ∧
        ∀ j : Position,
          Module.finrank A[X] (AffineCover X (C a) (C b) j) = 253 ∧
          (primitive j).Attachment (residueClosure A) a (b^exponent j) ∧
          (fresh j).Attachment (residueClosure A) a (b^exponent (flip j)) ∧
          (primitive j).ActionWitness (AlgebraicClosure (ResidueField A)) ∧
          (fresh j).ActionWitness (AlgebraicClosure (ResidueField A)) := by
  obtain ⟨A,inst,hd,hc,hl,hr,a,b,u,g,h⟩ := two_tails
  refine ⟨A,inst,hd,hc,hl,hr,a,b,u,g,fun j => ?_⟩
  obtain ⟨rank,hp,hf⟩ := h j
  exact ⟨rank,hp,hf,lifted_action _ _,lifted_action _ _⟩

end Mathieu.LocalTails.Tail
