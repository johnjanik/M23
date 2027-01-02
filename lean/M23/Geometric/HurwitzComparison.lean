import M23.Geometric.Specialization

/-!
Use the complex labelling supplied by the existing M23 interface, without
choosing a fresh bijection of Nielsen classes. The comparison in this module
is conditional on the given moduli algebra identification and HurwitzData.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu Mathieu.LocalTails M23Audit.Joint

section
variable {L : Type*} [CommRing L] [Algebra ℚ L] (b : A ≃ₐ[ℚ] L)
    (H : Nielsen.HurwitzData C2A C23A C23B L) (ρ : N →ₐ[ℚ] ℂ)

/-- The labelling on N-points is forced by the embedding and H.pts. -/
def viaComplex (b : A ≃ₐ[ℚ] L) : (L →ₐ[ℚ] N) ≃ Points :=
  let f := fun x : L →ₐ[ℚ] N => H.pts (ρ.comp x)
  have inj : Function.Injective f := by
    intro x y h
    have h' : ρ.comp x = ρ.comp y := H.pts.injective h
    apply AlgHom.ext
    intro a
    exact ρ.injective (congrArg (fun z => z a) h')
  letI : Finite Points := Finite.of_equiv (Fin 7) ordering
  letI : Finite (L →ₐ[ℚ] N) := Finite.of_injective f inj
  Equiv.ofBijective f (inj.bijective_of_nat_card_le (by
    rw [Nat.card_congr ordering.symm,Nat.card_fin,Nat.card_congr (pullback b),
        Hurwitz.card N poly_splits]))

theorem hurwitz_compatibility :
    ∃ (D : PatchData) (e : (L →ₐ[ℚ] N) ≃ Points) (c : Compatible D e)
      (q : Ideal (𝓞 N)) (π i : 𝓞 N),
      (∀ x, e x = H.pts (ρ.comp x)) ∧
      q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧ i^2 = -1 ∧
      c.i ∈ q.inertia Gal(N/ℚ) ∧ IsArithFrobAt ℤ c.f q ∧
      c.i ((π:N)^2) = (π:N)^2 ∧ c.f ((π:N)^2) = (π:N)^2 ∧
      (∃ h : q.IsMaximal, letI := h
                          letI := Ideal.Quotient.field q
                          ∀ x j, Marked q π (pullback b x) (location (zeta (Ideal.Quotient.mk q i)) j)
                            ↔ H.pts (ρ.comp x) ∈ fibre D j) := by
  obtain ⟨q,π,i,D,c,h⟩ := transport_compatibility b (viaComplex H ρ b)
  exact ⟨D,viaComplex H ρ b,c,q,π,i,fun _ => rfl,h⟩

/- The compatibility theorem implies uniqueness for the given moduli
algebra. The explicit rational component supplies existence. -/
include H ρ in
theorem hurwitz_unique (b : A ≃ₐ[ℚ] L) : ∃! _ : L →ₐ[ℚ] ℚ, True := by
  obtain ⟨_,_,c,_⟩ := hurwitz_compatibility b H ρ
  exact ⟨rational.comp b.symm.toAlgHom,trivial,fun _ _ => (at_most_one c).elim _ _⟩
end

section
variable {K : Type*} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} {π i : 𝓞 K}
variable [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23] [Q.LiesOver (span {(23:ℤ)})]
local instance : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q

/-- For an existing M23 reduction, compare its actual value with the
normalized chart at each point. No hypothesis compares the permutations. -/
theorem reduction_iff (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (e : Pt K ≃ Points) (r : Reduction (zeta (Ideal.Quotient.mk Q i)))
    (agree : ∀ x, Marked Q π x (r.value (e x))) :
    let ri : (Ideal.Quotient.mk Q i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    Nonempty (AtPlace Q π (r.patchData (primitive ri)) e) ↔ ∀ x, r.frob (r.frob x) = x := by
  have ri : (Ideal.Quotient.mk Q i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  let D := r.patchData (primitive ri)
  refine existing_patch_iff R e hp hi D ?_
  intro j t
  have h := agree (e.symm (D.patch j t))
  rw [Equiv.apply_symm_apply] at h
  have h' : r.value (D.patch j t) = location (zeta (Ideal.Quotient.mk Q i)) j :=
    r.marked j ((r.tails j).lifting.symm (t,origin j))
  rwa [h'] at h
end
end M23Audit.Chart
