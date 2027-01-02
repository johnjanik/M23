import M23.Wewers.Effective
import M23.Wewers.Invariants

/-!
From a closed boundary identification to the actual finite affine source.
At a finite coefficient level, V is the punctured completed piece, and
the other side of the boundary is the base change of the open algebra.
The boundary ideals I and J are independent of the divisor t.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine
open IsLocalization TensorProduct
variable {R : Type} [CommRing R] (t : R)
  {A C V : Type} [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
  [Algebra (Hat t) C] [IsScalarTower R (Hat t) C]
  [CommRing V] [Algebra (Hat t) V] [Algebra C V] [IsScalarTower (Hat t) C V]

local notation "W" => (Hat t ⊗[R] A)

abbrev transport (C : Type) [CommRing C] [Algebra (Hat t) C]
    [Algebra C V] [IsScalarTower (Hat t) C V] (u : V ≃ₐ[Hat t] W) : C →ₐ[Hat t] W :=
  u.toAlgHom.comp (IsScalarTower.toAlgHom (Hat t) C V)

variable [IsNoetherianRing R] (U : Type) [CommRing U] [Algebra R U] [Away t U]
  [Algebra U A] [IsScalarTower R U A] [Module.Finite U A] [Module.Finite (Hat t) C]
  [IsAdicComplete (Ideal.span {algebraMap R C t}) C]
  [Away (algebraMap (Hat t) C (inc t t)) V]

include U in
theorem effective_of_equiv (hc : IsLeftRegular (algebraMap R C t)) (u : V ≃ₐ[Hat t] W) :
    Effective t (transport t C u) := by
  let := (u.toRingEquiv.toRingHom.comp (algebraMap C V)).toAlgebra
  have : Away (algebraMap (Hat t) C (inc t t)) W :=
    (isLocalization_iff_of_ringEquiv (Submonoid.powers _) u.toRingEquiv).mp
      (inferInstanceAs (Away (algebraMap (Hat t) C (inc t t)) V))
  exact effective t U (transport t C u) (fun _ => rfl) hc

variable [Algebra.FormallyEtale (Hat t) V] [Algebra.FormallyEtale (Hat t) (Hat t ⊗[R] A)]
  (I : Ideal V) (J : Ideal (Hat t ⊗[R] A)) [IsAdicComplete I V] [IsAdicComplete J (Hat t ⊗[R] A)]
  (e : (V ⧸ I) ≃ₐ[Hat t] ((Hat t ⊗[R] A) ⧸ J))

/-- A boundary of the type used by FramedLifts.Descent. -/
def chartProblem : BoundaryProblem where
  base := Hat t
  left := V
  right := W
  I := I
  J := J
  special := e

include U in
/-- The closed isomorphism determines the overlap identification uniquely.
Its compatible pairs give a finite algebra with the prescribed restrictions. -/
theorem patch_boundary (hc : IsLeftRegular (algebraMap R C t)) :
    ∃! b : (chartProblem t I J e).Solution, Effective t (transport (A := A) (V := V) t C b.val) :=
  ⟨default, effective_of_equiv t U hc _, fun _ _ => Subsingleton.elim _ _⟩

end Mathieu.LocalTails.Affine
