import M23.Achiral
import M23.FixedPoint
import M23.LocalTails

/-!
A conditional link between local uniqueness and global descent.
See GeometricCompatibility and ModelDescent for the explicit seven-point instance.
-/
set_option autoImplicit false
namespace M23Audit.Joint
open Mathieu.LocalTails Mathieu.FixedPoint
variable {L K : Type*} [CommRing L] [Algebra ℚ L] [Field K] [Algebra ℚ K]

/-- Local permutations must be induced by actual automorphisms on the same points. -/
structure Compatible (D : PatchData) (e : (L →ₐ[ℚ] K) ≃ Points) where
  i : K ≃ₐ[ℚ] K
  f : K ≃ₐ[ℚ] K
  inertia : ∀ x, e (i.toAlgHom.comp x) = D.inertia (e x)
  frob : ∀ x, e (f.toAlgHom.comp x) = D.frob (e x)

variable {D : PatchData} {e : (L →ₐ[ℚ] K) ≃ Points}

theorem base_fixed (y : L →ₐ[ℚ] ℚ) (σ : K ≃ₐ[ℚ] K) :
    σ.toAlgHom.comp ((Algebra.ofId ℚ K).comp y) = (Algebra.ofId ℚ K).comp y := by
  ext a
  exact σ.commutes (y a)

theorem at_most_one (c : Compatible D e) : Subsingleton (L →ₐ[ℚ] ℚ) := by
  have fixed (y : L →ₐ[ℚ] ℚ) :
      D.inertia (e ((Algebra.ofId ℚ K).comp y)) = e ((Algebra.ofId ℚ K).comp y) ∧
      D.frob (e ((Algebra.ofId ℚ K).comp y)) = e ((Algebra.ofId ℚ K).comp y) := by
    rw [← c.inertia, ← c.frob, base_fixed, base_fixed]
    exact ⟨rfl,rfl⟩
  refine ⟨fun y z => ?_⟩
  have h := e.injective ((harmonic_unique D).unique (fixed y) (fixed z))
  apply AlgHom.ext
  intro a
  apply FaithfulSMul.algebraMap_injective ℚ K
  exact congrArg (fun x : L →ₐ[ℚ] K => x a) h

/-- Return a selected rational point and prove that every rational point equals it.
The second conjunct has no test on the competing point. -/
theorem unique_rational [IsGalois ℚ K] (c : Compatible D e)
    (slots : (L →ₐ[ℚ] K) ≃ Slots) (P : (L →ₐ[ℚ] K) → Prop)
    (stable : ∀ x, P x → ∀ σ : K ≃ₐ[ℚ] K, P (σ.toAlgHom.comp x))
    (ex : ∃ x, P x)
    (exclude : ∀ x, P x → ∀ j, slots x ≠ Sum.inr j) :
    ∃ y : L →ₐ[ℚ] ℚ, P ((Algebra.ofId ℚ K).comp y) ∧ ∀ z : L →ₐ[ℚ] ℚ, z = y := by
  obtain ⟨y,hy,_⟩ := unique_rational_witness slots P stable ex exclude
  exact ⟨y,hy,fun z => (at_most_one c).elim z y⟩

open Mathieu

/-- Explicit target for the geometric existence calculation. -/
def published : Points := ⟨Nielsen.cls THJ, ⟨THJ, THJ_mem, rfl⟩⟩

/-- A version using the actual harmonic fibre and the published triple.
The witness must independently be shown to pass the geometric test. -/
theorem rational_row_one [IsGalois ℚ K] (c : Compatible D e)
    (P : (L →ₐ[ℚ] K) → Prop)
    (stable : ∀ x, P x → ∀ σ : K ≃ₐ[ℚ] K, P (σ.toAlgHom.comp x))
    (passes : P (e.symm published))
    (exclude : ∀ x, P x → e x ∈ fibre D 0) :
    ∃ y : L →ₐ[ℚ] ℚ, P ((Algebra.ofId ℚ K).comp y) ∧
      (e ((Algebra.ofId ℚ K).comp y)).val = Nielsen.cls (T 1) ∧
      ∀ z : L →ₐ[ℚ] ℚ, z = y := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (exhaust D).1
  have only (x) (hx : P x) : e x = a := by
    simpa only [ha, Finset.mem_singleton] using exclude x hx
  have fix (σ : K ≃ₐ[ℚ] K) :
      σ.toAlgHom.comp (e.symm published) = e.symm published :=
    e.injective ((only _ (stable _ passes σ)).trans (only _ passes).symm)
  obtain ⟨y,hy⟩ := descends _ fix
  refine ⟨y,hy.symm ▸ passes,?_,fun z => (at_most_one c).elim z y⟩
  rw [hy, Equiv.apply_symm_apply]
  exact proposition_5_1

end M23Audit.Joint
