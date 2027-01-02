import M23.Wewers.CentralGalois
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
Witness the two central function-field constructions over algebraic
closures with all five positions using one common choice of constants.
The two witnesses do not specify a common valuation.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open HasEnoughRootsOfUnity

theorem generic_example :
    ∃ η ζ : AlgebraicClosure ℚ, IsPrimitiveRoot η 11 ∧ IsPrimitiveRoot ζ 12 ∧
      ∀ j : Position, ∃ h : Irreducible (equation η ζ j),
        letI : Fact (Irreducible (equation η ζ j)) := ⟨h⟩
        IsGalois (quotientBase (AlgebraicClosure ℚ)) (Cover η ζ j) ∧
          Module.finrank (quotientBase (AlgebraicClosure ℚ)) (Cover η ζ j) = 253 ∧
          ∃ σ τ : Cover η ζ j ≃ₐ[quotientBase (AlgebraicClosure ℚ)] Cover η ζ j,
            τ * σ = σ * τ ^ multiplier (11 - jump j) ∧ τ * σ ≠ σ * τ := by
  obtain ⟨η,hη⟩ := exists_isPrimitiveRoot (AlgebraicClosure ℚ) 11
  obtain ⟨ζ,hz⟩ := exists_isPrimitiveRoot (AlgebraicClosure ℚ) 12
  obtain ⟨ξ,hξ⟩ := exists_isPrimitiveRoot (AlgebraicClosure ℚ) 23
  exact ⟨η,ζ,hη,hz,fun j => ⟨equation_irreducible hη hz j,generic_cover j hη hz hξ⟩⟩

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem residue_example :
    ∃ ζ : AlgebraicClosure (ZMod 23), IsPrimitiveRoot ζ 12 ∧
      ∀ j : Position, Irreducible (equation 2 ζ j) ∧
        Module.finrank (RatFunc (AlgebraicClosure (ZMod 23))) (Cover 2 ζ j) = 23 ∧
        IsPurelyInseparable (RatFunc (AlgebraicClosure (ZMod 23))) (Cover 2 ζ j) := by
  have : NeZero ((12 : ℕ) : ZMod 23) := ⟨by decide⟩
  obtain ⟨ζ,hz⟩ := exists_isPrimitiveRoot (AlgebraicClosure (ZMod 23)) 12
  exact ⟨ζ,hz,fun j => ⟨equation_irreducible primitive_two hz j,
    degree 2 ζ j,purely_inseparable hz j⟩⟩

end Mathieu.LocalTails.Central
