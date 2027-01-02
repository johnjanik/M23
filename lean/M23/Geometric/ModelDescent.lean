import M23.Geometric.GeometricCompatibility
import M23.Geometric.BranchCycles

/-!
Use the marked coordinate in JointDescent. The degree-one record is indexed
by 5 in the zero-based model catalogue. The bijection on the other six is
arbitrary. No embedding order or choice of a prime is identified with a
complex branch-cycle order.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu Mathieu.LocalTails M23Audit.Joint

section
variable {K : Type*} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} {π i : 𝓞 K}
variable [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23]
local instance : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
local notation "red" => Ideal.Quotient.mk Q

/-- A geometric coordinate statement on the explicit model. The definition
of Marked uses the map forms and their evaluations, without any row labels. -/
theorem harmonic_iff (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1) (x : Pt K) :
    Marked Q π x (-1) ↔ coord x = 0 := by
  have ri : (red i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have rp : red π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hp,map_neg,map_ofNat,pzero,neg_zero]
  have rc : ∀ a, Reads Q π (coord a) (symbols (red i) (R.order a)) := R.read
  constructor
  · intro h
    have a : pos (R.order x) = 0 :=
      locations_injective (primitive ri)
        (((marked_iff R hp hi x (-1)).mp h).symm.trans (location_harmonic (primitive ri)).symm)
    have j : R.order x = 0 := (show ∀ m, pos m = 0 → m = 0 by decide) _ a
    have h' := rc x
    rw [j] at h'
    exact separates Q π rp h' (Or.inl ⟨rfl,rfl⟩)
  · intro h
    exact Or.inl ⟨h,Pointed.chart_zero⟩

/-- Stability is proved by eliminating the chosen place. No global
equivariance of that place is required. -/
theorem harmonic_stable (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) (hx : Marked Q π x (-1)) (σ : Gal(K/ℚ)) :
    Marked Q π (σ.toAlgHom.comp x) (-1) := by
  rw [harmonic_iff R hp hi] at hx ⊢
  change σ (coord x) = 0
  rw [hx,map_zero]

/-- The single required registration with the input data is the degree-one
record of the catalogue. Its permutation triple is checked in BranchCycles. -/
theorem use_joint_descent [IsGalois ℚ K] (R : Realization Q π i)
    (hp : π^4 = -23) (hi : i^2 = -1) (catalogue : Pt K ≃ Fin 7)
    (degree_one : coord (catalogue.symm 5) = 0) :
    let e := catalogue.trans Branch.records
    ∃ y : A →ₐ[ℚ] ℚ, Marked Q π ((Algebra.ofId ℚ K).comp y) (-1) ∧
      (e ((Algebra.ofId ℚ K).comp y)).val = Nielsen.cls (T 1) ∧
      ∀ z : A →ₐ[ℚ] ℚ, z = y := by
  let e := catalogue.trans Branch.records
  have ri : (red i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  obtain ⟨c⟩ := R.atPlace e
  refine rational_row_one c.toCompatible (fun x => Marked Q π x (-1))
    (harmonic_stable R hp hi) ?_ ?_
  · have h : e.symm published = catalogue.symm 5 := by
      apply e.symm_apply_eq.mpr
      rw [show e = catalogue.trans Branch.records from rfl,Equiv.trans_apply,
        Equiv.apply_symm_apply]
      exact Subtype.ext Branch.degree_one.symm
    rw [h,harmonic_iff R hp hi]
    exact degree_one
  · intro x hx
    apply (R.geometric e hp hi x 0).mp
    rwa [location_harmonic (primitive ri)]
end

/-- Closed application for the explicit model, uniformly in the ordering
of all six remaining records. Existence of an admissible catalogue is part
of the conclusion so the universal statement cannot be vacuous. -/
theorem catalogue_descent :
    ∃ (q : Ideal (𝓞 N)) (π : 𝓞 N),
      q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧
      (∃ c : Pt N ≃ Fin 7, coord (c.symm 5) = 0) ∧
      ∀ c : Pt N ≃ Fin 7, coord (c.symm 5) = 0 →
        ∃ (D : PatchData) (y : A →ₐ[ℚ] ℚ),
          Nonempty (AtPlace q π D (c.trans Branch.records)) ∧
          Marked q π ((Algebra.ofId ℚ N).comp y) (-1) ∧
          (Branch.records (c ((Algebra.ofId ℚ N).comp y))).val = Nielsen.cls (T 1) ∧
          ∀ z : A →ₐ[ℚ] ℚ, z = y := by
  obtain ⟨q,π,i,hq,h23,hp,hi,⟨d⟩⟩ := inhabited
  have := d.isMax
  have := characteristic q
  refine ⟨q,π,hq,h23,hp,?_,?_⟩
  · let a : Pt N := (Algebra.ofId ℚ N).comp rational
    let c := d.order.trans (Equiv.swap (d.order a) 5)
    have he : c a = 5 := Equiv.swap_apply_left _ _
    exact ⟨c,by rw [← he,c.symm_apply_apply]; exact rational_zero⟩
  · intro c hc
    obtain ⟨y,h,hr,hu⟩ := use_joint_descent d hp hi c hc
    let e := c.trans Branch.records
    exact ⟨d.patch e,y,d.atPlace e,h,hr,hu⟩

end M23Audit.Chart
