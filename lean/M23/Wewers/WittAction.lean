import M23.Wewers.WittBase
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Algebra.Ring.Aut

/-!
A field automorphism extends uniquely to the perfect closure. Applying it to
every Witt coefficient lifts the action to the complete coefficient ring and
fixes the Teichmüller representatives of the ground field.
-/

set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.WittAction

open WittBase

variable (F E : Type) [Field F] [Field E] [Algebra F E] [CharP E 23]

local notation "L" => PerfectClosure E 23
local notation "ι" => PerfectClosure.of E 23

def extend (σ : E ≃ₐ[F] E) : L →+* L :=
  PerfectClosure.lift E 23 L ((ι).comp σ.toRingEquiv.toRingHom)

theorem extend_of (σ : E ≃ₐ[F] E) (x : E) :
    extend F E σ (ι x) = ι (σ x) := rfl

theorem extend_one : extend F E 1 = RingHom.id L := by
  apply (PerfectClosure.lift E 23 L).symm.injective
  rfl

theorem extend_mul (σ τ : E ≃ₐ[F] E) :
    extend F E (σ * τ) = (extend F E σ).comp (extend F E τ) := by
  apply (PerfectClosure.lift E 23 L).symm.injective
  rfl

private def action (σ : E ≃ₐ[F] E) : W L →+* W L :=
  WittVector.map (extend F E σ)

private theorem action_one : action F E 1 = RingHom.id (W L) := by
  unfold action
  rw [extend_one, WittVector.map_id]

private theorem action_mul (σ τ : E ≃ₐ[F] E) :
    action F E (σ * τ) = (action F E σ).comp (action F E τ) := by
  apply RingHom.ext
  intro w
  apply WittVector.ext
  intro n
  simp only [action, WittVector.map_coeff, extend_mul, RingHom.comp_apply]

private def equiv (σ : E ≃ₐ[F] E) : W L ≃+* W L :=
  RingEquiv.ofRingHom (action F E σ) (action F E σ⁻¹)
    (by rw [← action_mul, mul_inv_cancel, action_one])
    (by rw [← action_mul, inv_mul_cancel, action_one])

def lift : (E ≃ₐ[F] E) →* (W L ≃+* W L) where
  toFun := equiv F E
  map_one' := by
    apply RingEquiv.ext
    intro w
    exact DFunLike.congr_fun (action_one F E) w
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro w
    exact DFunLike.congr_fun (action_mul F E σ τ) w

theorem lift_coeff (σ : E ≃ₐ[F] E) (w : W L) (n : ℕ) :
    (lift F E σ w).coeff n = extend F E σ (w.coeff n) := rfl

theorem lift_reduction (σ : E ≃ₐ[F] E) (w : W L) (x : E)
    (h : reduction L w = ι x) :
    reduction L (lift F E σ w) = ι (σ x) := by
  change extend F E σ (reduction L w) = _
  rw [h, extend_of]

theorem lift_teichmuller (σ : E ≃ₐ[F] E) (x : E) :
    lift F E σ (WittVector.teichmuller 23 (ι x)) = WittVector.teichmuller 23 (ι (σ x)) :=
  WittVector.map_teichmuller 23 (extend F E σ) (ι x)

theorem lift_teichmuller_base (σ : E ≃ₐ[F] E) (t : F) :
    lift F E σ (WittVector.teichmuller 23 (ι (algebraMap F E t))) =
      WittVector.teichmuller 23 (ι (algebraMap F E t)) := by
  rw [lift_teichmuller, σ.commutes]

theorem lift_injective : Function.Injective (lift F E) := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  have e := DFunLike.congr_fun h (WittVector.teichmuller 23 (ι x))
  rw [lift_teichmuller, lift_teichmuller] at e
  have he := congrArg (reduction L) e
  rw [reduce_teichmuller, reduce_teichmuller] at he
  exact (ι).injective he

end Mathieu.LocalTails.WittAction
