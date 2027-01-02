import M23.Geometric.Readout

/-!
The entire decomposition action at 23 over ℚ(√−23) on the seven points of
the displayed algebra. It is determined by the two signs on π and i.
-/
set_option autoImplicit false
namespace M23Audit.ResidueAction
open NumberField Ideal Hurwitz Chart
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

private theorem map_symbols {k : Type*} [Field k] (r : k →+* k) (i : k) (j : Fin 7) :
    (r (symbols i j).1, r (symbols i j).2) = symbols (r i) j := by
  fin_cases j <;> simp [symbols, map_ofNat]

private theorem neg_symbols {k : Type*} [Field k] (i : k) (j : Fin 7) :
    symbols (-i) j = symbols i (F j) := by
  fin_cases j <;> simp [symbols, F, Equiv.swap_apply_def, sub_eq_add_neg]

variable (Q : Ideal (𝓞 K)) [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23]
local instance : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
local notation "κ" => 𝓞 K ⧸ Q
local notation "red" => Ideal.Quotient.mk Q

omit [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23] in
private def residueMap (σ : Gal(K/ℚ)) (hs : σ ∈ MulAction.stabilizer Gal(K/ℚ) Q) :
    κ →+* κ :=
  Ideal.quotientMap Q (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) (by
    intro x hx
    have h := Ideal.smul_mem_pointwise_smul σ x Q hx
    rw [MulAction.mem_stabilizer_iff.mp hs] at h
    exact h)

omit [CharP (𝓞 K ⧸ Q) 23] in
private theorem read_sign (π : 𝓞 K) (σ : Gal(K/ℚ))
    (hs : σ ∈ MulAction.stabilizer Gal(K/ℚ) Q) (s : 𝓞 K) (hsq : s^2 = 1)
    (hp : σ (π:K) = s * (π:K)) {a : K} {i : κ} {j : Fin 7}
    (h : Reads Q π a (symbols i j)) :
    Reads Q π (σ a)
      ((symbols (residueMap Q σ hs i) j).1, (symbols (residueMap Q σ hs i) j).2 * red s) := by
  rw [← map_symbols]
  rcases h with ⟨rfl,h⟩|⟨b,rfl,h⟩
  · exact Or.inl ⟨map_zero _,by rw [h]; simp⟩
  let c := transport π b σ s hsq hp
  rw [← h]
  refine Or.inr ⟨c, rfl,Prod.ext rfl ?_⟩
  let m := MulSemiringAction.toAlgHom ℤ (𝓞 K) σ
  change red (m b.z * s) = _
  rw [map_mul]
  rfl

/-- Relative decomposition acts by one of four explicit permutations.
Both sign choices are uniform across the seven points. -/
theorem decomposition_image (π i : 𝓞 K) (hπ : π^4 = -23) (hi : i^2 = -1)
    {e : Pt K ≃ Fin 7} (he : ∀ x, Reads Q π (coord x) (symbols (red i) (e x)))
    (σ : Gal(K/ℚ)) (hs : σ ∈ MulAction.stabilizer Gal(K/ℚ) Q)
    (hbase : σ ((π : K)^2) = (π : K)^2) :
    (∀ x, e (σ.toAlgHom.comp x) = e x) ∨
    (∀ x, e (σ.toAlgHom.comp x) = I (e x)) ∨
    (∀ x, e (σ.toAlgHom.comp x) = F (e x)) ∨
    (∀ x, e (σ.toAlgHom.comp x) = I (F (e x))) := by
  have rp : red π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hπ,map_neg,map_ofNat,pzero,neg_zero]
  have hi' : (residueMap Q σ hs (red i))^2 = (red i)^2 := by
    rw [← map_pow,← map_pow,hi,map_neg,map_one,map_neg,map_one]
  rw [map_pow] at hbase
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hbase with h|h
  · have h1 (x : Pt K) := read_sign Q π σ hs 1 (by simp) (by simpa using h) (he x)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hi' with hr|hr
    · left
      intro x
      apply identify Q π rp he
      change Reads Q π (σ (coord x)) _
      simpa only [hr, map_one, mul_one, Prod.mk.eta] using h1 x
    · right; right; left
      intro x
      apply identify Q π rp he
      change Reads Q π (σ (coord x)) _
      simpa only [hr, neg_symbols, map_one, mul_one, Prod.mk.eta] using h1 x
  · have h1 (x : Pt K) := read_sign Q π σ hs (-1) (by simp) (by simpa using h) (he x)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hi' with hr|hr
    · right; left
      intro x
      apply identify Q π rp he
      change Reads Q π (σ (coord x)) _
      simpa only [hr, map_neg, map_one, mul_neg_one, inertia_list] using h1 x
    · right; right; right
      intro x
      apply identify Q π rp he
      change Reads Q π (σ (coord x)) _
      simpa only [hr, neg_symbols, map_neg, map_one, mul_neg_one, inertia_list] using h1 x

/-- On relative inertia the residue-field sign is necessarily positive. -/
theorem inertia_image (π i : 𝓞 K) (hπ : π^4 = -23)
    {e : Pt K ≃ Fin 7} (he : ∀ x, Reads Q π (coord x) (symbols (red i) (e x)))
    (σ : Gal(K/ℚ)) (hs : σ ∈ Q.inertia Gal(K/ℚ))
    (hbase : σ ((π : K)^2) = (π : K)^2) :
    (∀ x, e (σ.toAlgHom.comp x) = e x) ∨
    (∀ x, e (σ.toAlgHom.comp x) = I (e x)) := by
  have rp : red π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hπ,map_neg,map_ofNat,pzero,neg_zero]
  have hd := Ideal.inertia_le_stabilizer Q hs
  have hr : residueMap Q σ hd (red i) = red i := Ideal.Quotient.eq.mpr (hs i)
  rw [map_pow] at hbase
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hbase with h|h
  · left
    intro x
    apply identify Q π rp he
    change Reads Q π (σ (coord x)) _
    simpa only [hr, map_one, mul_one, Prod.mk.eta] using
      read_sign Q π σ hd 1 (by simp) (by simpa using h) (he x)
  · right
    intro x
    apply identify Q π rp he
    change Reads Q π (σ (coord x)) _
    simpa only [hr, map_neg, map_one, mul_neg_one, inertia_list] using
      read_sign Q π σ hd (-1) (by simp) (by simpa using h) (he x)

end
end M23Audit.ResidueAction
