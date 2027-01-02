import M23.Wewers.Example
import M23.Wewers.Formal
import Mathlib.Data.ZMod.QuotientRing

/-!
A test of adic gluing with identity restriction maps over the 23-adic
integers. The nth coefficient level has exactly 23^n elements.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.AdicExample
open AdicCompletion

abbrev Base := Hat (23 : ℤ)
abbrev π : Base := inc (23 : ℤ) 23
abbrev Fibre := Base ⧸ Ideal.span {π}
abbrev restriction := AlgHom.id Base Base
abbrev closed := AlgHom.id Base Fibre
abbrev projection := Ideal.Quotient.mkₐ Base (Ideal.span {π})

/-- The diagonal is the full ring of compatible pairs for identity maps. -/
def diagonal (S : Type) [CommRing S] [Algebra Base S] :
    Pairs (AlgHom.id Base S) (AlgHom.id Base S) ≃ₐ[Base] S :=
  AlgEquiv.ofBijective (Pairs.left _ _)
    ⟨Pairs.left_injective _ _ (fun _ _ h => h), fun x => ⟨⟨(x,x), rfl⟩, rfl⟩⟩

theorem regular23 : IsLeftRegular π :=
  regular (23 : ℤ) (fun _ _ h => mul_left_cancel₀ (by decide : (23 : ℤ) ≠ 0) h)

private theorem kernel (x : Base) : projection x = 0 ↔ algebraMap Base Base π ∣ x := by
  change Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem finite_closed : Module.Finite Base (Pairs closed closed) := by
  exact Module.Finite.of_surjective (diagonal Fibre).symm.toLinearMap
    (diagonal Fibre).symm.surjective

/-- Exercise the full boundary lift with its actual closed identification.
The lift is characterized by its action on the residue field. -/
theorem boundary23 :
    ∃! u : Base ≃ₐ[Base] Base, (∀ v, projection (u v) = projection v) ∧
      Pairs.AdicPatch restriction (u.toAlgHom.comp restriction) π := by
  have : IsAdicComplete (Ideal.span {π}) Base := IdentityChart.complete (23 : ℤ)
  have : IsAdicComplete (Ideal.span {algebraMap Base Base π}) Base := by
    rw [Algebra.algebraMap_self_apply]
    infer_instance
  have := finite_closed
  have surj : Function.Surjective projection := Ideal.Quotient.mkₐ_surjective _ _
  exact patch_adic_boundary restriction restriction π regular23 (AlgEquiv.refl (R := Base))
    closed closed projection projection (fun _ => rfl) (fun _ => rfl)
    surj surj kernel kernel (fun x => ⟨x,0,(sub_zero x).symm⟩)

/-- The lifted identity boundary recovers the diagonal patch. -/
theorem patch23 : Pairs.AdicPatch restriction restriction π := by
  obtain ⟨u,⟨_,h⟩,_⟩ := boundary23
  have eq : u = AlgEquiv.refl := AlgEquiv.ext fun x => u.commutes x
  subst u
  exact h

/-- Reduction of the completed coefficient ring modulo π^n gives ℤ/23^nℤ. -/
def residue (n : ℕ) : (Base ⧸ Ideal.span {π ^ n}) ≃+* ZMod (23 ^ n) := by
  have surj (c : Base) : ∃ x : ℤ, π ^ n ∣ c - inc 23 x := by
    obtain ⟨x,u,h⟩ := approximate (23 : ℤ) n c
    exact ⟨x,u,sub_eq_iff_eq_add'.mpr h⟩
  let e := (recover_thickening (23 : ℤ) (Algebra.ofId ℤ Base) n surj
    (fun _ h => descend (23 : ℤ) n h)).choose
  have hi : Ideal.span {π ^ n} = Ideal.span {algebraMap ℤ Base 23} ^ n :=
    (Ideal.span_singleton_pow _ _).symm
  have hj : Ideal.span {algebraMap ℤ ℤ 23} ^ n = Ideal.span {((23 ^ n : ℕ) : ℤ)} := by
    rw [Ideal.span_singleton_pow, Algebra.algebraMap_self_apply, Nat.cast_pow]
    rfl
  exact ((Ideal.quotientEquivAlgOfEq ℤ hi).trans
    (e.symm.trans (Ideal.quotientEquivAlgOfEq ℤ hj))).toRingEquiv.trans
      (Int.quotientSpanNatEquivZMod (23 ^ n))

abbrev Source := Pairs restriction restriction
abbrev Level (n : ℕ) := Source ⧸ Ideal.span {algebraMap Base Source (π ^ n)}

/-- Apply the comparison theorem at every level, including the actual closed fibre. -/
theorem level_card (n : ℕ) : Nat.card (Level n) = 23 ^ n := by
  let D := Base ⧸ Ideal.span {π ^ n}
  let r := AlgHom.id Base D
  let q := Ideal.Quotient.mkₐ Base (Ideal.span {π ^ n})
  have surj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have ker (x : Base) : q x = 0 ↔ algebraMap Base Base (π ^ n) ∣ x := by
    change Ideal.Quotient.mk (Ideal.span {π ^ n}) x = 0 ↔ π ^ n ∣ x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨e,_⟩ := patch23.level _ _ _ n r r q q q (fun _ => rfl) (fun _ => rfl)
    surj surj ker ker ker
  exact (Nat.card_congr ((e.trans (diagonal D)).toEquiv.trans (residue n).toEquiv)).trans
    (Nat.card_zmod _)

/-- The hypotheses hold over nonzero rings, and the glued source retains a
regular parameter and the expected number of sections at every finite level. -/
structure Control : Prop where
  patch : Pairs.AdicPatch restriction restriction π
  charts : Nontrivial Base
  closedCharts : Nontrivial Fibre
  source : Nontrivial Source
  closedSource : Nontrivial (Pairs closed closed)
  regularSource : IsLeftRegular (algebraMap Base Source π)
  closedCard : Nat.card (Pairs closed closed) = 23
  levels : ∀ n, Nat.card (Level n) = 23 ^ n

theorem controls23 : Control := by
  have base : Nontrivial Base := IdentityChart.controls23.formal
  have e : Fibre ≃+* ZMod 23 := by
    have h := residue 1
    rw [pow_one, pow_one] at h
    exact h
  have fibre : Nontrivial Fibre := by
    have h := (IdentityChart.controls23.fibres 1 Nat.one_pos).2
    rwa [pow_one] at h
  exact ⟨patch23, base, fibre, (diagonal Base).symm.injective.nontrivial,
    (diagonal Fibre).symm.injective.nontrivial,
    Pairs.adic_regular restriction restriction π regular23 regular23,
    (Nat.card_congr ((diagonal Fibre).toEquiv.trans e.toEquiv)).trans (Nat.card_zmod _),
    level_card⟩

end Mathieu.LocalTails.Affine.AdicExample
