import M23.Wewers.GlobalCompletionBranchAction

/-! The horizontal deck transformation must permute the wild disks. -/
set_option autoImplicit false
open PowerSeries
namespace Mathieu.LocalTails.Central.Branch
variable {R : Type} [CommRing R] {η ζ : R}

theorem horizontal_fixed_mark_impossible (hη : IsPrimitiveRoot η 11)
    (hζ : IsPrimitiveRoot ζ 12) (j : Position) (s : Bool) (i : Fin 11) :
    rotateSeries hη (translation (point η ζ j s i) Polynomial.X) ≠
      translation (point η ζ j s i) (rotatePoly hη Polynomial.X) := by
  intro h
  have e := (rotateSeries hη).injective
    ((rotated_translation hη ζ j s i Polynomial.X).trans h.symm)
  have t (w : R) : translation w Polynomial.X = X + C w := Polynomial.eval₂_X _ _
  rw [t,t,point_rotate hη] at e
  have u : IsUnit (point η ζ j s i) := by
    apply IsUnit.mul _ ((hη.isUnit (by decide)).pow _)
    cases s
    · exact isUnit_one
    · exact (hζ.isUnit (by decide)).pow _
  have e' := congrArg (constantCoeff (R := R)) e
  simp only [map_add,constantCoeff_X,zero_add,constantCoeff_C] at e'
  exact hη.ne_one (by decide) (u.mul_right_cancel (e'.trans (one_mul _).symm))

end Mathieu.LocalTails.Central.Branch
