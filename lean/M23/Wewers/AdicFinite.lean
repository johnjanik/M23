import M23.AffinePatch
import Mathlib.Algebra.Module.Projective

/-!
Lift a finite generating set of the closed fibre. Only the base needs
to be complete. The algebra itself need only be separated.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open AdicCompletion
variable {R : Type} [CommRing R]

private theorem precomplete_free (I : Ideal R) [IsPrecomplete I R] (n : ℕ) :
    IsPrecomplete I (Fin n → R) := by
  apply of_surjective_iff.mp
  intro y
  choose x hx using fun i => of_surjective I R (piEquivFin I n y i)
  refine ⟨x, (piEquivFin I n).injective ?_⟩
  funext i
  rw [piEquivFin_apply]
  exact hx i

/-- A surjection with the indicated principal kernel and finite target
detects finiteness over a complete coefficient ring. -/
theorem finite_of_reduction (π : R) [IsAdicComplete (Ideal.span {π}) R]
    {B D : Type} [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    [IsHausdorff (Ideal.span {algebraMap R B π}) B] [Module.Finite R D]
    (d : B →ₐ[R] D) (surj : Function.Surjective d)
    (ker : RingHom.ker d = Ideal.span {algebraMap R B π}) : Module.Finite R B := by
  let I := Ideal.span {π}
  have : IsHausdorff I B := by
    apply (IsHausdorff.map_algebraMap_iff (S := B)).mp
    unfold I
    rw [Ideal.map_span, Set.image_singleton]
    infer_instance
  obtain ⟨n,F,hF⟩ := Module.Finite.exists_fin' R D
  obtain ⟨L,hL⟩ := Module.projective_lifting_property d.toLinearMap F surj
  have := precomplete_free I n
  apply Module.Finite.of_surjective L
  apply surjective_of_mkQ_comp_surjective (I := I)
  intro y
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x,hx⟩ := hF (d b)
  have eq : d (L x) = d b := (LinearMap.congr_fun hL x).trans hx
  refine ⟨x,?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  unfold I
  rw [Ideal.map_span, Set.image_singleton, ← ker, RingHom.mem_ker, map_sub, eq, sub_self]

end Mathieu.LocalTails.Affine
