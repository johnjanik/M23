import M23.Geometric.GeometricCompatibility

/-!
A genuine PatchData with the correct marked values and an impossible Frobenius.
Its Frobenius cycles through all four points on the two double fibres.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu.LocalTails M23Audit.Joint

def wrong : Equiv.Perm (Fin 7) := Equiv.swap 3 4 * F

def cross (j : Position) (t : Choice j) : Choice (flip j) :=
  ⟨if j = 4 then 1 - t.val % 2 else t.val % 2, by
    have h := (show ∀ l, 2 ≤ 11 * jump l by decide) (flip j)
    split <;> omega⟩

set_option maxHeartbeats 3000000 in
theorem cross_ok : ∀ j (t : Choice j), wrong (slot j t) = slot (flip j) (cross j t) :=
  by decide +kernel

def twisted (a : Fin 7 ≃ Points) : PatchData where
  toPatchCore := (orderedPatch a).toPatchCore
  inertia := (orderedPatch a).inertia
  step := (orderedPatch a).step
  frob := a.permCongr wrong
  transport j t := by
    refine ⟨cross j t, ?_⟩
    change a.permCongr wrong (a (slot j t)) = a (slot (flip j) (cross j t))
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,cross_ok]

theorem twisted_square (a : Fin 7 ≃ Points) :
    ¬ ∀ x, (twisted a).frob ((twisted a).frob x) = x := by
  intro h
  have he : a.permCongr wrong (a.permCongr wrong (a 3)) = a 3 := h _
  rw [Equiv.permCongr_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at he
  exact (show wrong (wrong 3) ≠ 3 by decide) (a.injective he)

/-- All indexed choices agree point for point. Even so the second Frobenius
has no lift above the ordered base at the chosen prime. -/
theorem negative_control :
    ∃ (q : Ideal (𝓞 N)) (π i : 𝓞 N) (d : Realization q π i) (e : Pt N ≃ Points)
      (D : PatchData), q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧ i^2 = -1 ∧
      Nonempty (AtPlace q π (d.patch e) e) ∧
      D.toPatchCore = (d.patch e).toPatchCore ∧ D.inertia = (d.patch e).inertia ∧
      (letI := d.isMax
       letI := Ideal.Quotient.field q
       ∀ j t, Marked q π (e.symm (D.patch j t)) (location (zeta (Ideal.Quotient.mk q i)) j)) ∧
      ¬ Nonempty (AtPlace q π D e) := by
  obtain ⟨q,π,i,hq,h23,hp,hi,⟨d⟩⟩ := inhabited
  have := d.isMax
  have := characteristic q
  let := Ideal.Quotient.field q
  let e := d.order.trans ordering
  let a := d.order.symm.trans e
  let D := twisted a
  have hm : ∀ j t, Marked q π (e.symm (D.patch j t)) (location (zeta (Ideal.Quotient.mk q i)) j) := by
    intro j t
    rw [d.geometric e hp hi,Equiv.apply_symm_apply]
    exact (mem_fibre _ _ _).mpr ⟨t,rfl⟩
  exact ⟨q,π,i,d,e,D,hq,h23,hp,hi,d.atPlace e,rfl,rfl,hm,
    fun h => twisted_square a ((existing_patch_iff d e hp hi D hm).mp h)⟩

end M23Audit.Chart
