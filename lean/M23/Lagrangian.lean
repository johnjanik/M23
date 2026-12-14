/-
Lagrangian subspaces of parabolic cohomology.

Let `V` be a finite-dimensional representation of a group with an invariant symmetric
nondegenerate form `B`, and `A` an invariant subspace that is its own orthogonal.  Let
`g` be a tuple with product one such that

* for each `i`, every vector of `V/A` fixed by `g i` is the image of a vector of `V` fixed
  by `g i` (exactness on local invariants);
* `V` and `V/A` have no nonzero vector fixed by all `g i`.

Then `W = H1par(A)` injects into `H1par(V)` with quotient `H1par(V/A)`, its dimension is
half of that of `H1par(V)`, and it is its own orthogonal for the cup product.  This is the
linear algebra behind Theorem A of [GM]; the Golay code enters only through the first
condition, which is where perfectness is used (`M23.PerfectCode`).

[GM] J. A. Janik, The Golay code and the arithmetic of the Mathieu M23 cover, Theorem 4.1.
-/
import M23.Cup

namespace Parabolic

open Module

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [Module k V]

theorem apply_inv_apply (ρ : Representation k Γ V) (γ : Γ) (x : V) : ρ γ (ρ γ⁻¹ x) = x := by
  rw [← map_mul_apply, mul_inv_cancel, map_one]
  rfl

theorem sub_one_apply (ρ : Representation k Γ V) (γ : Γ) (x : V) :
    (ρ γ - 1) x = ρ γ x - x := by
  simp

/-- The fixed space of `γ` on an invariant subspace `A` is the fixed space on `V` cut by
`A`. -/
theorem map_ker_subrepresentation (ρ : Representation k Γ V) (A : Submodule k V)
    (hA : ∀ γ, A ≤ A.comap (ρ γ)) (γ : Γ) :
    (LinearMap.ker (ρ.subrepresentation A hA γ - 1)).map A.subtype =
      LinearMap.ker (ρ γ - 1) ⊓ A := by
  have memF : ∀ x, x ∈ LinearMap.ker (ρ γ - 1) ↔ ρ γ x = x := fun x => by
    rw [LinearMap.mem_ker, sub_one_apply, sub_eq_zero]
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, memF]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, a.2⟩
    have h1 := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    simpa [sub_eq_zero] using h1
  · rintro ⟨hx, hxA⟩
    refine ⟨⟨x, hxA⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
    simp [hx]

theorem finrank_ker_subrepresentation (ρ : Representation k Γ V) (A : Submodule k V)
    (hA : ∀ γ, A ≤ A.comap (ρ γ)) (γ : Γ) :
    Module.finrank k (LinearMap.ker (ρ γ - 1) ⊓ A : Submodule k V) =
      Module.finrank k (LinearMap.ker (ρ.subrepresentation A hA γ - 1)) := by
  rw [← map_ker_subrepresentation ρ A hA γ]
  exact Submodule.finrank_map_subtype_eq _ _

/-- Conjugate elements have fixed spaces of the same dimension. -/
theorem finrank_fixed_conj [FiniteDimensional k V] (ρ : Representation k Γ V) (h γ : Γ) :
    finrank k (LinearMap.ker (ρ (h * γ * h⁻¹) - 1)) = finrank k (LinearMap.ker (ρ γ - 1)) := by
  have key : ∀ h γ : Γ, finrank k (LinearMap.ker (ρ γ - 1)) ≤
      finrank k (LinearMap.ker (ρ (h * γ * h⁻¹) - 1)) := by
    intro h γ
    have hinj : Function.Injective (ρ h) := fun x y hxy => by
      have e := congrArg (ρ h⁻¹) hxy
      rwa [← map_mul_apply, ← map_mul_apply, inv_mul_cancel, map_one] at e
    have hle : (LinearMap.ker (ρ γ - 1)).map (ρ h) ≤ LinearMap.ker (ρ (h * γ * h⁻¹) - 1) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, sub_one_apply, sub_eq_zero] at hx
      rw [LinearMap.mem_ker, sub_one_apply, sub_eq_zero, map_mul_apply, map_mul_apply,
        ← map_mul_apply ρ h⁻¹ h, inv_mul_cancel, map_one, one_apply_eq_self, hx]
    calc finrank k (LinearMap.ker (ρ γ - 1))
        = finrank k ((LinearMap.ker (ρ γ - 1)).map (ρ h)) :=
          (Submodule.equivMapOfInjective (ρ h) hinj _).finrank_eq
      _ ≤ _ := Submodule.finrank_mono hle
  refine le_antisymm ?_ (key h γ)
  have e := key h⁻¹ (h * γ * h⁻¹)
  have e' : h⁻¹ * (h * γ * h⁻¹) * h⁻¹⁻¹ = γ := by group
  rwa [e'] at e

/-- An invariant subspace that is its own orthogonal for an invariant symmetric
nondegenerate form. -/
structure IsLagrangian (ρ : Representation k Γ V) (B : LinearMap.BilinForm k V)
    (A : Submodule k V) : Prop where
  stable : ∀ γ, A ≤ A.comap (ρ γ)
  invariant : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v
  symm : B.IsSymm
  nondeg : B.Nondegenerate
  orth : B.orthogonal A = A

/-- The conditions on the tuple. -/
structure Admissible (ρ : Representation k Γ V) (A : Submodule k V) {r : ℕ} (g : Fin r → Γ) :
    Prop where
  prod : (List.ofFn g).prod = 1
  local_exact : ∀ i v, ρ (g i) v - v ∈ A → ∃ u, ρ (g i) u = u ∧ v - u ∈ A
  no_inv : ∀ v, (∀ i, ρ (g i) v = v) → v = 0
  no_inv_quot : ∀ v, (∀ i, ρ (g i) v - v ∈ A) → v ∈ A

namespace IsLagrangian

variable {ρ : Representation k Γ V} {B : LinearMap.BilinForm k V} {A : Submodule k V}
  (h : IsLagrangian ρ B A)
include h

theorem isotropic {a a' : V} (ha : a ∈ A) (ha' : a' ∈ A) : B a a' = 0 := by
  have h1 : a' ∈ B.orthogonal A := h.orth.symm ▸ ha'
  exact h1 a ha

/-- `g - 1` and `g⁻¹ - 1` are adjoint up to sign. -/
theorem adjoint (γ : Γ) (y x : V) :
    B y (ρ γ x - x) = -B ((ρ γ - 1) (ρ γ⁻¹ y)) x := by
  have h3 : B y (ρ γ x) = B (ρ γ⁻¹ y) x := by
    conv_lhs => rw [← apply_inv_apply ρ γ y]
    exact h.invariant _ _ _
  rw [sub_one_apply, apply_inv_apply, map_sub, h3, LinearMap.map_sub₂]
  ring

theorem subtype_equivariant : Equivariant (ρ.subrepresentation A h.stable) ρ A.subtype :=
  fun _ _ => rfl

theorem mkQ_equivariant : Equivariant ρ (ρ.quotient A h.stable) A.mkQ :=
  fun _ _ => rfl

variable [FiniteDimensional k V]

theorem two_mul_finrank : 2 * finrank k A = finrank k V := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal h.nondeg A
  rw [h.orth] at h1
  have h2 := Submodule.finrank_le A
  omega

/-- The image of `g - 1` is the orthogonal of the fixed space. -/
theorem range_eq_orthogonal_ker (γ : Γ) :
    LinearMap.range (ρ γ - 1) = B.orthogonal (LinearMap.ker (ρ γ - 1)) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩ y hy
    have hy' : ρ γ y = y := by
      have := LinearMap.mem_ker.mp hy
      rwa [sub_one_apply, sub_eq_zero] at this
    show B y ((ρ γ - 1) v) = 0
    rw [sub_one_apply, map_sub, sub_eq_zero]
    conv_lhs => rw [← hy']
    exact h.invariant _ _ _
  · have h1 := LinearMap.finrank_range_add_finrank_ker (ρ γ - 1)
    have h2 := LinearMap.BilinForm.finrank_orthogonal h.nondeg (LinearMap.ker (ρ γ - 1))
    omega

/-- **Fixed spaces.**  If the fixed vectors of `γ` in `V/A` lift to fixed vectors, the fixed
space of `γ` on `A` has half the dimension of its fixed space on `V`
[GM, Corollary 2.4]. -/
theorem finrank_fixed (γ : Γ) (hloc : ∀ v, ρ γ v - v ∈ A → ∃ u, ρ γ u = u ∧ v - u ∈ A) :
    finrank k (LinearMap.ker (ρ γ - 1)) =
      2 * finrank k (LinearMap.ker (ρ.subrepresentation A h.stable γ - 1)) := by
  have e0' := finrank_ker_subrepresentation ρ A h.stable γ
  -- rank and nullity of `γ - 1` on `A`
  have hker : LinearMap.ker ((ρ γ - 1) ∘ₗ A.subtype) =
      LinearMap.ker (ρ.subrepresentation A h.stable γ - 1) := by
    ext a
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    constructor
    · intro ha
      exact Subtype.ext (by simpa using ha)
    · intro ha
      simpa using congrArg Subtype.val ha
  have hrange : LinearMap.range ((ρ γ - 1) ∘ₗ A.subtype) = A.map (ρ γ - 1) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have e1 := LinearMap.finrank_range_add_finrank_ker ((ρ γ - 1) ∘ₗ A.subtype)
  rw [hker, hrange] at e1
  -- the image of `A` is the orthogonal of `A + F`
  have e4 : A.map (ρ γ - 1) = B.orthogonal (A ⊔ LinearMap.ker (ρ γ - 1)) := by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩ y hy
      obtain ⟨a', ha', f', hf', rfl⟩ := Submodule.mem_sup.mp hy
      have h1 : B a' ((ρ γ - 1) a) = 0 :=
        h.isotropic ha' (by rw [sub_one_apply]; exact A.sub_mem (h.stable γ ha) ha)
      have h2 : B f' ((ρ γ - 1) a) = 0 := by
        have : (ρ γ - 1) a ∈ B.orthogonal (LinearMap.ker (ρ γ - 1)) := by
          rw [← h.range_eq_orthogonal_ker]
          exact ⟨a, rfl⟩
        exact this f' hf'
      show B (a' + f') ((ρ γ - 1) a) = 0
      rw [LinearMap.map_add₂, h1, h2, add_zero]
    · intro x hx
      have hxA : x ∈ A := by
        rw [← h.orth]
        intro a ha
        exact hx a (Submodule.mem_sup_left ha)
      have hxR : x ∈ LinearMap.range (ρ γ - 1) := by
        rw [h.range_eq_orthogonal_ker]
        intro y hy
        exact hx y (Submodule.mem_sup_right hy)
      obtain ⟨v, rfl⟩ := hxR
      rw [sub_one_apply] at hxA
      obtain ⟨u, hu, hvu⟩ := hloc v hxA
      refine ⟨v - u, hvu, ?_⟩
      rw [sub_one_apply, sub_one_apply, map_sub, hu]
      abel
  have e2 := LinearMap.BilinForm.finrank_orthogonal h.nondeg (A ⊔ LinearMap.ker (ρ γ - 1))
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.ker (ρ γ - 1))
  have e5 := h.two_mul_finrank
  have e6 := Submodule.finrank_le (A ⊔ LinearMap.ker (ρ γ - 1))
  rw [e4] at e1
  rw [inf_comm] at e3
  omega

/-- Under the same hypothesis the fixed space of `γ` on `V/A` has the dimension of its
fixed space on `A`. -/
theorem finrank_fixed_quot (γ : Γ)
    (hloc : ∀ v, ρ γ v - v ∈ A → ∃ u, ρ γ u = u ∧ v - u ∈ A) :
    finrank k (LinearMap.ker (ρ.quotient A h.stable γ - 1)) =
      finrank k (LinearMap.ker (ρ.subrepresentation A h.stable γ - 1)) := by
  have hmap : (LinearMap.ker (ρ γ - 1)).map A.mkQ =
      LinearMap.ker (ρ.quotient A h.stable γ - 1) := by
    ext c
    rw [LinearMap.mem_ker, sub_one_apply, sub_eq_zero]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : ρ γ v = v := by
        have := LinearMap.mem_ker.mp hv
        rwa [sub_one_apply, sub_eq_zero] at this
      show A.mkQ (ρ γ v) = A.mkQ v
      rw [hv']
    · intro hc
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective A c
      rw [Representation.quotient_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hc
      obtain ⟨u, hu, hvu⟩ := hloc v hc
      refine ⟨u, LinearMap.mem_ker.mpr (by rw [sub_one_apply, hu, sub_self]), ?_⟩
      refine (Submodule.Quotient.eq A).mpr ?_
      have : u - v = -(v - u) := by abel
      rw [this]
      exact A.neg_mem hvu
  have e1 := LinearMap.finrank_range_add_finrank_ker
    (A.mkQ ∘ₗ (LinearMap.ker (ρ γ - 1)).subtype)
  have hrange : finrank k (LinearMap.range (A.mkQ ∘ₗ (LinearMap.ker (ρ γ - 1)).subtype)) =
      finrank k (LinearMap.ker (ρ.quotient A h.stable γ - 1)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
  have hker : finrank k (LinearMap.ker (A.mkQ ∘ₗ (LinearMap.ker (ρ γ - 1)).subtype)) =
      finrank k (LinearMap.ker (ρ.subrepresentation A h.stable γ - 1)) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ,
      ← Submodule.finrank_map_subtype_eq (LinearMap.ker (ρ γ - 1)), Submodule.map_comap_subtype]
    exact finrank_ker_subrepresentation ρ A h.stable γ
  have e2 := h.finrank_fixed γ hloc
  rw [hrange, hker] at e1
  omega

variable {r : ℕ} {g : Fin r → Γ}

/-- `V` has no coinvariants when it has no invariants. -/
theorem iSup_range_eq_top (hinv : ∀ v, (∀ i, ρ (g i) v = v) → v = 0) :
    ⨆ i, LinearMap.range (ρ (g i) - 1) = ⊤ := by
  have h0 : B.orthogonal (⨆ i, LinearMap.range (ρ (g i) - 1)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    refine (Submodule.mem_bot k).mpr (hinv x fun i => ?_)
    rw [← sub_eq_zero]
    refine h.nondeg.2 _ fun y => ?_
    rw [h.adjoint, neg_eq_zero]
    exact hx _ (Submodule.mem_iSup_of_mem i ⟨_, rfl⟩)
  have h1 := LinearMap.BilinForm.finrank_orthogonal h.nondeg
    (⨆ i, LinearMap.range (ρ (g i) - 1))
  rw [h0, finrank_bot] at h1
  have h2 := Submodule.finrank_le (⨆ i, LinearMap.range (ρ (g i) - 1))
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- `A` has no coinvariants when `V/A` has no invariants. -/
theorem iSup_range_sub_eq_top (hq : ∀ v, (∀ i, ρ (g i) v - v ∈ A) → v ∈ A) :
    ⨆ i, LinearMap.range (ρ.subrepresentation A h.stable (g i) - 1) = ⊤ := by
  have hle : ⨆ i, A.map (ρ (g i) - 1) ≤ A := iSup_le fun i => by
    rintro _ ⟨a, ha, rfl⟩
    rw [sub_one_apply]
    exact A.sub_mem (h.stable _ ha) ha
  have horth : B.orthogonal (⨆ i, A.map (ρ (g i) - 1)) = A := by
    apply le_antisymm
    · intro x hx
      refine hq x fun i => ?_
      rw [← h.orth]
      intro a ha
      show B a (ρ (g i) x - x) = 0
      rw [h.adjoint, neg_eq_zero]
      exact hx _ (Submodule.mem_iSup_of_mem i ⟨_, h.stable _ ha, rfl⟩)
    · exact h.orth.symm.le.trans (LinearMap.BilinForm.orthogonal_le hle)
  have key : ⨆ i, A.map (ρ (g i) - 1) = A := by
    have h1 := LinearMap.BilinForm.orthogonal_orthogonal h.nondeg h.symm.isRefl
      (⨆ i, A.map (ρ (g i) - 1))
    rw [horth, h.orth] at h1
    exact h1.symm
  apply Submodule.map_injective_of_injective A.injective_subtype
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  refine Eq.trans ?_ key
  congr 1
  funext i
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, a.2, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, by simp⟩

/-! ### The Lagrangian -/

variable (hg : Admissible ρ A g)
include hg

omit [FiniteDimensional k V] in
theorem quot_no_inv (c : V ⧸ A) (hc : ∀ i, ρ.quotient A h.stable (g i) c = c) : c = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective A c
  rw [Submodule.Quotient.mk_eq_zero]
  refine hg.no_inv_quot v fun i => ?_
  have h1 := hc i
  rw [Representation.quotient_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at h1
  exact h1

omit [FiniteDimensional k V] in
theorem quot_local_exact (i : Fin r) (c : V ⧸ A) (hc : ρ.quotient A h.stable (g i) c = c) :
    ∃ b, ρ (g i) b = b ∧ A.mkQ b = c := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective A c
  rw [Representation.quotient_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hc
  obtain ⟨u, hu, hvu⟩ := hg.local_exact i v hc
  refine ⟨u, hu, (Submodule.Quotient.eq A).mpr ?_⟩
  have : u - v = -(v - u) := by abel
  rw [this]
  exact A.neg_mem hvu

omit [FiniteDimensional k V] in
/-- `H1par(A) → H1par(V)` is injective. -/
theorem sub_injective : Function.Injective (H1par.map g h.subtype_equivariant) :=
  H1par.map_injective g h.subtype_equivariant h.mkQ_equivariant A.injective_subtype
    (LinearMap.exact_subtype_mkQ A) (h.quot_no_inv hg)

omit [FiniteDimensional k V] in
/-- `H1par(A) → H1par(V) → H1par(V/A)` is exact. -/
theorem exact : Function.Exact (H1par.map g h.subtype_equivariant)
    (H1par.map g h.mkQ_equivariant) :=
  H1par.exact g h.subtype_equivariant h.mkQ_equivariant A.injective_subtype
    A.mkQ_surjective (LinearMap.exact_subtype_mkQ A) hg.prod (h.quot_local_exact hg)

/-- `H1par(V) → H1par(V/A)` is surjective. -/
theorem quot_surjective : Function.Surjective (H1par.map g h.mkQ_equivariant) :=
  H1par.map_surjective g h.subtype_equivariant h.mkQ_equivariant A.mkQ_surjective
    (LinearMap.exact_subtype_mkQ A) (h.iSup_range_sub_eq_top hg.no_inv_quot)

/-- `dim H1par(V) = 2 dim H1par(A)`. -/
theorem finrank_H1par_eq :
    finrank k (H1par ρ g) = 2 * finrank k (H1par (ρ.subrepresentation A h.stable) g) := by
  have hV := finrank_H1par ρ g hg.prod hg.no_inv (h.iSup_range_eq_top hg.no_inv)
  have hA := finrank_H1par (ρ.subrepresentation A h.stable) g hg.prod
    (fun a ha => Subtype.ext (hg.no_inv a fun i => congrArg Subtype.val (ha i)))
    (h.iSup_range_sub_eq_top hg.no_inv_quot)
  have hfix : ∀ i, finrank k (LinearMap.ker (ρ (g i) - 1)) =
      2 * finrank k (LinearMap.ker (ρ.subrepresentation A h.stable (g i) - 1)) :=
    fun i => h.finrank_fixed (g i) (hg.local_exact i)
  have e := h.two_mul_finrank
  rw [Finset.sum_congr rfl fun i _ => hfix i, ← Finset.mul_sum, ← e] at hV
  have e' : r * (2 * finrank k A) = 2 * (r * finrank k A) := by ring
  rw [e'] at hV
  omega

/-- The image of `H1par(A)` in `H1par(V)`. -/
def W : Submodule k (H1par ρ g) := LinearMap.range (H1par.map g h.subtype_equivariant)

omit hg [FiniteDimensional k V] in
/-- The cup product vanishes on `W`. -/
theorem cup_eq_zero {x y : H1par ρ g} (hx : x ∈ h.W (g := g)) (hy : y ∈ h.W (g := g)) :
    cup ρ g B h.invariant x y = 0 := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [H1par.map_mk, H1par.map_mk]
  refine cup_eq_zero_of_isotropic h.invariant h.stable (fun _ ha _ ha' => h.isotropic ha ha')
    (fun i => ?_) (fun i => ((b : Fin r → A) i).2)
  obtain ⟨v, hv⟩ := (mem_Zpar.mp a.2).2 i
  exact ⟨v, v.2, congrArg Subtype.val hv⟩

omit [FiniteDimensional k V] in
theorem finrank_W :
    finrank k (h.W (g := g)) = finrank k (H1par (ρ.subrepresentation A h.stable) g) :=
  LinearMap.finrank_range_of_inj (h.sub_injective hg)

/-- **`W` is Lagrangian**: it is its own orthogonal for the cup product. -/
theorem orthogonal_W : (cup ρ g B h.invariant).orthogonal (h.W (g := g)) = h.W (g := g) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun y hy x hx => h.cup_eq_zero hx hy) ?_
  have nd : (cup ρ g B h.invariant).Nondegenerate :=
    cup_nondegenerate h.invariant h.symm h.nondeg
  have h1 := LinearMap.BilinForm.finrank_orthogonal nd (h.W (g := g))
  have h2 := h.finrank_W hg
  have h3 := h.finrank_H1par_eq hg
  omega

end IsLagrangian

end Parabolic
