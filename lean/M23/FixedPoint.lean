/-
Conditional descent of a marked Hurwitz point. The local labelling is
arbitrary, with no equivariance assumption. Only the generic test must
be Galois stable. The geometric hypotheses are explained in
notes/conceptual-fixed-point.md.
-/
import Mathlib.FieldTheory.Galois.Infinite

namespace Mathieu.FixedPoint

variable {L K : Type*} [CommRing L] [Algebra ℚ L] [Field K] [Algebra ℚ K]
  [IsGalois ℚ K]

/-- A fixed K-point factors through a rational point, even for infinite
Galois extensions. -/
theorem descends (x : L →ₐ[ℚ] K)
    (fixed : ∀ σ : K ≃ₐ[ℚ] K, σ.toAlgHom.comp x = x) :
    ∃ y : L →ₐ[ℚ] ℚ, (Algebra.ofId ℚ K).comp y = x := by
  have range : ∀ a, ∃ r : ℚ, algebraMap ℚ K r = x a := by
    intro a
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x a)).mpr
    intro σ
    exact congrArg (fun f : L →ₐ[ℚ] K => f a) (fixed σ)
  choose f hf using range
  have inj := FaithfulSMul.algebraMap_injective ℚ K
  let y : L →ₐ[ℚ] ℚ :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, hf, hf])
      commutes' := fun r => inj ((hf _).trans (x.commutes r)) }
  exact ⟨y, AlgHom.ext hf⟩

/-- The three local types have 1, 2 and 4 geometric lifts. -/
abbrev Slots := Unit ⊕ (Fin 2 ⊕ Fin 4)

/-- The generic property holds at exactly one rational point. This makes
no assertion about rational points failing the property. -/
theorem unique_rational_witness
    (slots : (L →ₐ[ℚ] K) ≃ Slots)
    (P : (L →ₐ[ℚ] K) → Prop)
    (stable : ∀ x, P x → ∀ σ : K ≃ₐ[ℚ] K, P (σ.toAlgHom.comp x))
    (exists_generic : ∃ x, P x)
    (exclude : ∀ x, P x → ∀ j, slots x ≠ Sum.inr j) :
    ∃! y : L →ₐ[ℚ] ℚ, P ((Algebra.ofId ℚ K).comp y) := by
  have only : ∀ x, P x → slots x = Sum.inl () := by
    intro x hx
    cases e : slots x with
    | inl u => cases u; rfl
    | inr j => exact (exclude x hx j e).elim
  obtain ⟨x, hx⟩ := exists_generic
  have eqx : ∀ z, P z → z = x :=
    fun z hz => slots.injective ((only z hz).trans (only x hx).symm)
  obtain ⟨y, hy⟩ := descends x (fun σ => eqx _ (stable x hx σ))
  refine ⟨y, (congrArg P hy).mpr hx, ?_⟩
  intro z hz
  apply AlgHom.ext
  intro a
  apply FaithfulSMul.algebraMap_injective ℚ K
  exact congrArg (fun f : L →ₐ[ℚ] K => f a) ((eqx _ hz).trans hy.symm)

end Mathieu.FixedPoint
