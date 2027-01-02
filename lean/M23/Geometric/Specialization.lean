import M23.Geometric.ModelDescent

/-!
Equivariance of the marked coordinate and transport to another presentation
of the same coefficient algebra.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu.LocalTails M23Audit.Joint

section
variable {K : Type*} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} {π i : 𝓞 K}
variable [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23]
local instance : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem marked_inertia (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) (u : 𝓞 K ⧸ Q) :
    Marked Q π (R.τ.toAlgHom.comp x) u ↔ Marked Q π x u := by
  rw [marked_iff R hp hi,marked_iff R hp hi,R.actI,pos_I]

theorem marked_frobenius (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) (u : 𝓞 K ⧸ Q) :
    Marked Q π (R.φ.toAlgHom.comp x) (u^23) ↔ Marked Q π x u := by
  have ri : (Ideal.Quotient.mk Q i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  rw [marked_iff R hp hi,marked_iff R hp hi,R.actF,pos_F,
    ← (location_signature (primitive ri) (pos (R.order x))).2.2]
  exact ⟨fun h => frobenius_inj _ 23 h, fun h => congrArg (·^23) h⟩
end

variable {L : Type*} [CommRing L] [Algebra ℚ L]

def pullback (b : A ≃ₐ[ℚ] L) : (L →ₐ[ℚ] N) ≃ Pt N where
  toFun y := y.comp b.toAlgHom
  invFun x := x.comp b.symm.toAlgHom
  left_inv y := by
    apply AlgHom.ext
    intro l
    exact congrArg y (b.apply_symm_apply l)
  right_inv x := by
    apply AlgHom.ext
    intro l
    exact congrArg x (b.symm_apply_apply l)

/-- Transport the two actual witnesses and the geometric fibre statement along
any chosen isomorphism from the explicit algebra to a moduli algebra. -/
theorem transport_compatibility (b : A ≃ₐ[ℚ] L) (e : (L →ₐ[ℚ] N) ≃ Points) :
    ∃ (Q : Ideal (𝓞 N)) (π i : 𝓞 N) (D : PatchData) (c : Compatible D e),
      Q.IsPrime ∧ Q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧ i^2 = -1 ∧
      c.i ∈ Q.inertia Gal(N/ℚ) ∧ IsArithFrobAt ℤ c.f Q ∧
      c.i ((π:N)^2) = (π:N)^2 ∧ c.f ((π:N)^2) = (π:N)^2 ∧
      (∃ h : Q.IsMaximal, letI := h
                          letI := Ideal.Quotient.field Q
                          ∀ x j, Marked Q π (pullback b x) (location (zeta (Ideal.Quotient.mk Q i)) j)
                            ↔ e x ∈ fibre D j) := by
  obtain ⟨q,π,i,hq,h23,hp,hi,⟨d⟩⟩ := inhabited
  have := d.isMax
  have := characteristic q
  let a := (pullback b).symm.trans e
  let D := d.patch a
  obtain ⟨c⟩ := d.atPlace a
  have he (x) : a (pullback b x) = e x := by simp [a]
  have comm (g : Gal(N/ℚ)) (x : L →ₐ[ℚ] N) :
      g.toAlgHom.comp (pullback b x) = pullback b (g.toAlgHom.comp x) := rfl
  have ci (x) : e (c.i.toAlgHom.comp x) = D.inertia (e x) := by
    rw [← he,← he x,← comm,c.inertia]
  have cf (x) : e (c.f.toAlgHom.comp x) = D.frob (e x) := by
    rw [← he,← he x,← comm,c.frob]
  refine ⟨q,π,i,D,⟨c.i,c.f,ci,cf⟩,hq,h23,hp,hi,c.isInertia,c.isFrob,c.overBaseI,
    c.overBaseF,d.isMax,?_⟩
  let := Ideal.Quotient.field q
  intro x j
  rw [d.geometric a hp hi,he]

end M23Audit.Chart
