import M23.Wewers.Patch
import M23.Wewers.Lattice
import Mathlib.RingTheory.TensorProduct.Basic

/-!
Finiteness of the algebra of compatible pairs. A finite set of open
generators controls denominators. A second finite set contains the tensor
coordinates of the completed generators. Membership in their joint span
descends even though the open algebra need not be finite over the base.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine
open TensorProduct IsLocalization
variable {R : Type} [CommRing R] (t : R) {A : Type} [CommRing A] [Algebra R A]

theorem open_lattice (U : Type) [CommRing U] [Algebra R U] [Away t U]
    [Algebra U A] [IsScalarTower R U A] [Module.Finite U A] :
    ∃ L : Submodule R A, L.FG ∧ ∀ a, ∃ n : ℕ, t ^ n • a ∈ L := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := U) (M := A)
  let L := Submodule.span R (s : Set A)
  refine ⟨L, ⟨s,rfl⟩, ?_⟩
  intro a
  have ha : a ∈ Submodule.span U (s : Set A) := by rw [hs]; exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact L.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m,?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm (t ^ n) (t ^ m) x]
    exact L.add_mem (L.smul_mem _ hn) (L.smul_mem _ hm)
  | smul u x _ hx =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨k,r,e⟩ := Away.surj t u
    refine ⟨k+n,?_⟩
    rw [pow_add, mul_smul, smul_comm (t ^ n) u, ← IsScalarTower.algebraMap_smul U (t ^ k),
      map_pow, ← mul_smul, mul_comm, e, IsScalarTower.algebraMap_smul]
    exact L.smul_mem r hn

private def extended (L : Submodule R A) : Submodule (Hat t) (Hat t ⊗[R] A) :=
  Submodule.span (Hat t) ((fun a : A => (1 ⊗ₜ[R] a : Hat t ⊗[R] A)) '' (L : Set A))

private theorem extended_mono {L M : Submodule R A} (h : L ≤ M) :
    extended t L ≤ extended t M := Submodule.span_mono (Set.image_mono h)

private theorem tensor_bound (w : Hat t ⊗[R] A) :
    ∃ L : Submodule R A, L.FG ∧ w ∈ extended t L := by
  induction w using TensorProduct.inductionOn with
  | tmul s a =>
    let L := Submodule.span R ({a} : Set A)
    have h : 1 ⊗ₜ[R] a ∈ extended t L :=
      Submodule.subset_span ⟨a, Submodule.mem_span_singleton_self a, rfl⟩
    refine ⟨L, Submodule.fg_span_singleton a, ?_⟩
    have hs := (extended t L).smul_mem s h
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hs
  | add x y hx hy =>
    obtain ⟨L,hL,hx⟩ := hx
    obtain ⟨M,hM,hy⟩ := hy
    exact ⟨L ⊔ M, hL.sup hM, (extended t (L ⊔ M)).add_mem
      (extended_mono t le_sup_left hx) (extended_mono t le_sup_right hy)⟩

private theorem finite_bound (J : Submodule (Hat t) (Hat t ⊗[R] A)) (hJ : J.FG) :
    ∃ L : Submodule R A, L.FG ∧ J ≤ extended t L := by
  induction J, hJ using Submodule.fg_induction with
  | singleton w =>
    obtain ⟨L,hL,hw⟩ := tensor_bound t w
    exact ⟨L,hL,Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)⟩
  | sup _ _ _ _ hx hy =>
    obtain ⟨L,hL,hx⟩ := hx
    obtain ⟨M,hM,hy⟩ := hy
    exact ⟨L ⊔ M, hL.sup hM, sup_le (hx.trans (extended_mono t le_sup_left))
      (hy.trans (extended_mono t le_sup_right))⟩

abbrev openMap (A : Type) [CommRing A] [Algebra R A] : A →ₐ[R] Hat t ⊗[R] A :=
  Algebra.TensorProduct.includeRight

variable {C : Type} [CommRing C] [Algebra R C] [Algebra (Hat t) C] [IsScalarTower R (Hat t) C]

abbrev Glued (j : C →ₐ[Hat t] (Hat t ⊗[R] A)) :=
  Pairs (openMap t A) (j.restrictScalars R)

theorem finite_pairs [IsNoetherianRing R] [Module.Finite (Hat t) C]
    (U : Type) [CommRing U] [Algebra R U] [Away t U]
    [Algebra U A] [IsScalarTower R U A] [Module.Finite U A]
    (j : C →ₐ[Hat t] (Hat t ⊗[R] A)) (hj : Function.Injective j) :
    Module.Finite R (Glued t j) := by
  obtain ⟨L,hL,hopen⟩ := open_lattice (A := A) t U
  have fg : (LinearMap.range j.toLinearMap).FG := by
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  obtain ⟨M,hM,hclosed⟩ := finite_bound t _ fg
  let p := Pairs.left (openMap t A) (j.restrictScalars R)
  have bound (b : Glued t j) : p b ∈ L ⊔ M := by
    apply descend_span t
    · obtain ⟨n,hn⟩ := hopen (p b)
      exact ⟨n, (le_sup_left : L ≤ L ⊔ M) hn⟩
    · apply extended_mono t (le_sup_right : M ≤ L ⊔ M)
      exact hclosed ⟨Pairs.right (openMap t A) (j.restrictScalars R) b, b.property.symm⟩
  have : Module.Finite R ↥(L ⊔ M) := Module.Finite.iff_fg.mpr (hL.sup hM)
  apply Module.Finite.of_injective (p.toLinearMap.codRestrict (L ⊔ M) bound)
  intro b c h
  exact Pairs.left_injective (openMap t A) (j.restrictScalars R) hj (congrArg Subtype.val h)

end Mathieu.LocalTails.Affine
