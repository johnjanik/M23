import M23.Wewers.IntegralSpecialTail

/-! Invariants on the reciprocal affine chart of the normalized tail.
Galois descent in the function field and integrally closedness recover
the actual coordinate ring. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.Affine
open Marking Polynomial
variable {i : Tail} {k : Type} [Field k] [CharP k 23]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

private theorem invariant_integral {R K L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (f : R →+* K)
    (hf : let := f.toAlgebra; IsFractionRing R K) (x : L)
    (hx : ((algebraMap K L).comp f).IsIntegralElem x)
    (he : ∀ g : L ≃ₐ[K] L, g x = x) : ∃ a : R, algebraMap K L (f a) = x := by
  let := f.toAlgebra
  have : IsFractionRing R K := hf
  let := ((algebraMap K L).comp f).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y,rfl⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr he)
  have hy : IsIntegral R y := isIntegral_algebraMap_iff.mp (show IsIntegral R (algebraMap K L y) from hx)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  exact ⟨a,congrArg _ ha⟩

theorem invariant_disk (x : disk i k) (he : ∀ g : i.Closure k ≃ₐ[RatFunc k] i.Closure k,
    g x.val = x.val) : ∃ a : A, toDisk i k a = x := by
  have := i.generic_galois k
  obtain ⟨f,hf⟩ := invariant_integral (coordinate (invert k)) (fraction _) x.val x.property he
  have hf' : algebraMap k[X] (RatFunc k) f ∈ A := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  exact ⟨⟨_,hf'⟩,Subtype.ext hf⟩

end Mathieu.LocalTails.Tail.Affine
