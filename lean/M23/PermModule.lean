/-
The permutation module.

For a field `k` and `n` points: the permutation representation of `Sym(n)` on `k^n`, the
standard symmetric form, the vector `𝟙` of all ones, the subspace `P0` of vectors of
coordinate sum zero, and the dimension of the fixed space of a permutation, which is its
number of cycles (fixed points included).  When `n` is nonzero in `k`, `k^n` is the direct
sum of `P0` and the line through `𝟙`, so the fixed space on `P0` is one dimension smaller.

Used for `k = 𝔽₂` and `n = 23` in [GM, Section 2.3].
-/
import M23.Lagrangian
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace PermModule

open Module

variable (k : Type*) [Field k] (n : ℕ)

/-- The permutation representation: `(σ v) i = v (σ⁻¹ i)`. -/
def permRep : Representation k (Equiv.Perm (Fin n)) (Fin n → k) where
  toFun σ := LinearMap.funLeft k k (σ⁻¹ : Equiv.Perm (Fin n))
  map_one' := LinearMap.ext fun v => funext fun i => by simp [LinearMap.funLeft_apply]
  map_mul' σ τ := LinearMap.ext fun v => funext fun i => by
    simp [LinearMap.funLeft_apply, mul_inv_rev]

/-- The standard symmetric form `u · v = ∑ uᵢ vᵢ`. -/
def dot : LinearMap.BilinForm k (Fin n → k) :=
  LinearMap.mk₂ k (fun u v => ∑ i, u i * v i)
    (fun u u' v => by simp [add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_left_comm])

/-- The vector of all ones. -/
def one : Fin n → k := fun _ => 1

/-- The vectors of coordinate sum zero. -/
def P0 : Submodule k (Fin n → k) := LinearMap.ker (dot k n (one k n))

variable {k n}

@[simp] theorem permRep_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → k) (i : Fin n) :
    permRep k n σ v i = v (σ⁻¹ i) := rfl

@[simp] theorem dot_apply (u v : Fin n → k) : dot k n u v = ∑ i, u i * v i := rfl

theorem dot_permRep (σ : Equiv.Perm (Fin n)) (u v : Fin n → k) :
    dot k n (permRep k n σ u) (permRep k n σ v) = dot k n u v := by
  simp only [dot_apply, permRep_apply]
  exact Equiv.sum_comp σ⁻¹ (fun i => u i * v i)

theorem dot_isSymm : (dot k n).IsSymm := ⟨fun u v => by simp [mul_comm]⟩

theorem dot_comm (u v : Fin n → k) : dot k n u v = dot k n v u := dot_isSymm.eq u v

theorem dot_single (v : Fin n → k) (i : Fin n) : dot k n v (Pi.single i 1) = v i := by
  simp [Pi.single_apply]

theorem dot_nondegenerate : (dot k n).Nondegenerate := by
  refine ⟨fun x hx => funext fun i => ?_, fun y hy => funext fun i => ?_⟩
  · have := hx (Pi.single i 1)
    rwa [dot_single] at this
  · have := hy (Pi.single i 1)
    rwa [dot_comm, dot_single] at this

theorem dot_one (v : Fin n → k) : dot k n (one k n) v = ∑ i, v i := by
  simp [one]

theorem mem_P0 {v : Fin n → k} : v ∈ P0 k n ↔ ∑ i, v i = 0 := by
  rw [P0, LinearMap.mem_ker, dot_one]

theorem permRep_one (σ : Equiv.Perm (Fin n)) : permRep k n σ (one k n) = one k n := rfl

theorem dot_one_one : dot k n (one k n) (one k n) = (n : k) := by
  simp [one]

theorem P0_stable (σ : Equiv.Perm (Fin n)) : P0 k n ≤ (P0 k n).comap (permRep k n σ) := by
  intro v hv
  rw [mem_P0] at hv
  rw [Submodule.mem_comap, mem_P0, ← hv]
  exact Equiv.sum_comp σ⁻¹ v

variable (k n) in
/-- The representation on `P0`. -/
def rep0 : Representation k (Equiv.Perm (Fin n)) (P0 k n) :=
  (permRep k n).subrepresentation (P0 k n) P0_stable

/-! ### Fixed vectors -/

variable (k) in
/-- The permutations fixing a vector. -/
def fixer (v : Fin n → k) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | permRep k n σ v = v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Parabolic.map_mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Parabolic.map_mul_apply, inv_mul_cancel, map_one]
    rfl

theorem mem_fixer {v : Fin n → k} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fixer k v ↔ permRep k n σ v = v := Iff.rfl

theorem fixed_apply {v : Fin n → k} {σ : Equiv.Perm (Fin n)} (h : σ ∈ fixer k v) (i : Fin n) :
    v (σ i) = v i := by
  have h' : permRep k n σ⁻¹ v = v := (fixer k v).inv_mem h
  have := congrFun h' i
  simpa using this

/-- A vector fixed by a set of permutations generating a transitive group is constant. -/
theorem const_of_fixed {S : Set (Equiv.Perm (Fin n))}
    (htrans : ∀ x y, ∃ σ ∈ Subgroup.closure S, σ x = y) {v : Fin n → k}
    (hv : ∀ σ ∈ S, permRep k n σ v = v) (x y : Fin n) : v x = v y := by
  obtain ⟨σ, hσ, rfl⟩ := htrans x y
  have : Subgroup.closure S ≤ fixer k v := (Subgroup.closure_le _).mpr hv
  exact (fixed_apply (this hσ) x).symm

/-- **Fixed space of a permutation.**  If `ℓ` labels the cycles of `σ`, the fixed space of
`σ` on `k^n` has the dimension of the set of labels. -/
theorem finrank_fixed {L : Type*} [Fintype L] (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → L)
    (hsurj : Function.Surjective ℓ) (hinv : ∀ i, ℓ (σ i) = ℓ i)
    (horb : ∀ i j, ℓ i = ℓ j → ∃ τ ∈ Subgroup.zpowers σ, τ i = j) :
    finrank k (LinearMap.ker (permRep k n σ - 1)) = Fintype.card L := by
  have hinj := LinearMap.funLeft_injective_of_surjective k k ℓ hsurj
  have hrange : LinearMap.range (LinearMap.funLeft k k ℓ) =
      LinearMap.ker (permRep k n σ - 1) := by
    ext v
    rw [LinearMap.mem_ker, Parabolic.sub_one_apply, sub_eq_zero]
    constructor
    · rintro ⟨w, rfl⟩
      funext i
      simp only [permRep_apply, LinearMap.funLeft_apply]
      have e : σ (σ⁻¹ i) = i := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel]
        rfl
      have := hinv (σ⁻¹ i)
      rw [e] at this
      rw [this]
    · intro hv
      have hz : Subgroup.zpowers σ ≤ fixer k v := (Subgroup.zpowers_le).mpr hv
      obtain ⟨s, hs⟩ := hsurj.hasRightInverse
      refine ⟨fun l => v (s l), funext fun i => ?_⟩
      rw [LinearMap.funLeft_apply]
      obtain ⟨τ, hτ, hτi⟩ := horb (s (ℓ i)) i (hs (ℓ i))
      have := fixed_apply (hz hτ) (s (ℓ i))
      rw [hτi] at this
      exact this.symm
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- The dimension of the fixed space of a permutation is its number of cycles, fixed
points included. -/
theorem finrank_fixed_eq_card_orbits (σ : Equiv.Perm (Fin n)) :
    finrank k (LinearMap.ker (permRep k n σ - 1)) =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine finrank_fixed σ (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
    (fun i => ?_) (fun i j h => ?_)
  · exact Quotient.sound' ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
  · obtain ⟨⟨τ, hτ⟩, h'⟩ := Quotient.exact' h
    refine ⟨τ⁻¹, inv_mem hτ, ?_⟩
    rw [← h']
    show τ⁻¹ (τ j) = j
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel]
    rfl

theorem finrank_P0 (hn : (n : k) ≠ 0) : finrank k (P0 k n) + 1 = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (dot k n (one k n))
  have h2 : LinearMap.range (dot k n (one k n)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨(c / n) • one k n, by rw [map_smul, dot_one_one, smul_eq_mul, div_mul_cancel₀ _ hn]⟩
  rw [h2, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h1
  show finrank k (LinearMap.ker (dot k n (one k n))) + 1 = n
  omega

/-- On `P0` the fixed space is one dimension smaller. -/
theorem finrank_fixed_P0 (hn : (n : k) ≠ 0) (σ : Equiv.Perm (Fin n)) :
    finrank k (LinearMap.ker (rep0 k n σ - 1)) + 1 =
      finrank k (LinearMap.ker (permRep k n σ - 1)) := by
  have e0 := Parabolic.finrank_ker_subrepresentation (permRep k n) (P0 k n) P0_stable σ
  have hone : one k n ∈ LinearMap.ker (permRep k n σ - 1) := by
    rw [LinearMap.mem_ker, Parabolic.sub_one_apply, permRep_one, sub_self]
  have hnot : one k n ∉ P0 k n := by
    rw [P0, LinearMap.mem_ker, dot_one_one]
    exact hn
  have hP0 := finrank_P0 (k := k) hn
  have hsup : LinearMap.ker (permRep k n σ - 1) ⊔ P0 k n = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : P0 k n < LinearMap.ker (permRep k n σ - 1) ⊔ P0 k n :=
      lt_of_le_of_ne le_sup_right fun h => hnot (by rw [h]; exact Submodule.mem_sup_left hone)
    have h2 := Submodule.finrank_lt_finrank_of_lt h1
    have h3 := Submodule.finrank_le (LinearMap.ker (permRep k n σ - 1) ⊔ P0 k n)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3 ⊢
    omega
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (permRep k n σ - 1))
    (P0 k n)
  rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  unfold rep0
  omega

/-! ### Crossed homomorphisms -/

/-- **Shapiro's lemma in degree one.**  Let `H` be a transitive group of permutations and
suppose every additive function on the stabilizer of a point vanishes.  Then every crossed
homomorphism from `H` to the permutation module is principal.

For `Z` a crossed homomorphism, `h ↦ Z h x0` is additive on the stabilizer of `x0`, so it
vanishes; hence `N x = Z γ x` does not depend on the choice of `γ` with `γ x0 = x`, and
`Z γ = N - γ N`. -/
theorem crossed_eq_coboundary (H : Subgroup (Equiv.Perm (Fin n))) (x0 : Fin n)
    (htrans : ∀ x, ∃ σ : H, (σ : Equiv.Perm (Fin n)) x0 = x)
    (hstab : ∀ φ : H → k,
      (∀ h h' : H, (h : Equiv.Perm (Fin n)) x0 = x0 → (h' : Equiv.Perm (Fin n)) x0 = x0 →
        φ (h * h') = φ h + φ h') →
      ∀ h : H, (h : Equiv.Perm (Fin n)) x0 = x0 → φ h = 0)
    (Z : H → Fin n → k) (hZ : ∀ γ δ : H, Z (γ * δ) = Z γ + permRep k n γ (Z δ)) :
    ∃ N : Fin n → k, ∀ γ : H, Z γ = N - permRep k n γ N := by
  have hcoord : ∀ (γ δ : H) (x : Fin n),
      Z (γ * δ) x = Z γ x + Z δ ((γ : Equiv.Perm (Fin n))⁻¹ x) := by
    intro γ δ x
    rw [hZ]
    rfl
  have hφ : ∀ h : H, (h : Equiv.Perm (Fin n)) x0 = x0 → Z h x0 = 0 := by
    refine hstab (fun h => Z h x0) fun h h' hh _ => ?_
    have e : (h : Equiv.Perm (Fin n))⁻¹ x0 = x0 := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact hh.symm
    show Z (h * h') x0 = Z h x0 + Z h' x0
    rw [hcoord, e]
  choose s hs using htrans
  -- the value `Z δ y` depends only on `y = δ x0`
  have hwd : ∀ (δ : H) (y : Fin n), (δ : Equiv.Perm (Fin n)) x0 = y → Z δ y = Z (s y) y := by
    intro δ y hδ
    have hh : (((s y)⁻¹ * δ : H) : Equiv.Perm (Fin n)) x0 = x0 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hδ,
        Equiv.Perm.inv_eq_iff_eq, hs]
    have e : δ = s y * ((s y)⁻¹ * δ) := by group
    have e2 : ((s y : H) : Equiv.Perm (Fin n))⁻¹ y = x0 := by
      rw [Equiv.Perm.inv_eq_iff_eq, hs]
    have h1 := hcoord (s y) ((s y)⁻¹ * δ) y
    rw [← e, e2, hφ _ hh, add_zero] at h1
    exact h1
  refine ⟨fun x => Z (s x) x, fun γ => funext fun x => ?_⟩
  have h1 := hcoord γ (s ((γ : Equiv.Perm (Fin n))⁻¹ x)) x
  have h2 : ((γ * s ((γ : Equiv.Perm (Fin n))⁻¹ x) : H) : Equiv.Perm (Fin n)) x0 = x := by
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hs]
    exact Equiv.apply_symm_apply _ x
  rw [hwd _ x h2] at h1
  rw [Pi.sub_apply, permRep_apply, h1]
  abel

end PermModule
