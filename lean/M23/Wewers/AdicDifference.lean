import M23.Wewers.Patch
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
A difference decomposition on the closed fibre lifts to a decomposition
on the full adic overlap. The ideal here is the ideal of definition for
the family and can differ from the parameter cutting out a patch.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine.Pairs
open AdicCompletion
variable {R A C W : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
    [Algebra R A] [Algebra R C] [Algebra R W]

private theorem complete_over_base (π : R) (S : Type) [CommRing S] [Algebra R S]
    [IsAdicComplete (Ideal.span {algebraMap R S π}) S] :
    IsAdicComplete (Ideal.span {π}) S := by
  apply (IsAdicComplete.map_algebraMap_iff (S := S) (Ideal.span {π}) S).mp
  rw [Ideal.map_span, Set.image_singleton]
  infer_instance

/-- Successively correct the difference modulo each power of π. Completeness
on the charts gives the two limits, and separatedness gives equality in W. -/
theorem adic_difference (f : A →ₐ[R] W) (g : C →ₐ[R] W) (π : R)
    [IsAdicComplete (Ideal.span {algebraMap R A π}) A]
    [IsAdicComplete (Ideal.span {algebraMap R C π}) C]
    [IsAdicComplete (Ideal.span {algebraMap R W π}) W]
    (mod : ∀ x : W, ∃ a c, algebraMap R W π ∣ x - (f a - g c)) :
    ∀ x : W, ∃ a c, x = f a - g c := by
  let I : Ideal R := Ideal.span {π}
  have : IsAdicComplete I A := complete_over_base π A
  have : IsAdicComplete I C := complete_over_base π C
  have : IsAdicComplete I W := complete_over_base π W
  let p := LinearMap.fst R A C
  let q := LinearMap.snd R A C
  let d := f.toLinearMap.comp p - g.toLinearMap.comp q
  have h : Function.Surjective ((I • (⊤ : Submodule R W)).mkQ.comp d) := by
    intro z
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨a,c,hac⟩ := mod x
    refine ⟨(a,c), Eq.symm ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    unfold I
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hac
  intro x
  obtain ⟨y,hy⟩ := map_surjective_of_mkQ_comp_surjective h (of I W x)
  obtain ⟨a,ha⟩ := of_surjective I A (map I p y)
  obtain ⟨c,hc⟩ := of_surjective I C (map I q y)
  refine ⟨a,c,of_injective I W ?_⟩
  unfold d at hy
  rw [map_sub, LinearMap.sub_apply, ← map_comp_apply, ← map_comp_apply, ← ha, ← hc,
    map_of, map_of] at hy
  rw [map_sub]
  exact hy.symm

end Mathieu.LocalTails.Affine.Pairs
