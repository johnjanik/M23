import M23.Wewers.TailMonodromy

/-! The labelled action for the polynomial before the substitution t = T^n. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial M23.Kit

variable (i : Tail) (K : Type) [Field K]

def polynomial : (RatFunc K)[X] :=
  (i.prodQ K).map (algebraMap K (RatFunc K)) - C RatFunc.X

abbrev PolySheets := ↥((i.polynomial K).rootSet (i.polynomial K).SplittingField)

def polyPermutation (e : i.PolySheets K ≃ Fin 23) : (i.polynomial K).Gal →* P23 :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)

def Recognized : Prop := ∃ e : i.PolySheets K ≃ Fin 23, (i.polyPermutation K e).range = M23

theorem polyPermutation_apply (e : i.PolySheets K ≃ Fin 23) (σ : (i.polynomial K).Gal)
    (s : i.PolySheets K) : i.polyPermutation K e σ (e s) = e (σ • s) := by
  change e (σ • e.symm (e s)) = _
  rw [e.symm_apply_apply]

theorem polyPermutation_injective (e : i.PolySheets K ≃ Fin 23) :
    Function.Injective (i.polyPermutation K e) := by
  intro σ τ h
  apply Gal.ext
  intro x hx
  let s : i.PolySheets K := ⟨x,hx⟩
  have eq := congrArg (fun g : P23 => g (e s)) h
  rw [polyPermutation_apply, polyPermutation_apply] at eq
  exact congrArg Subtype.val (e.injective eq)

end Mathieu.LocalTails.Tail
