/-
Result A: the Golay Lagrangian [GM, Theorem 4.1], and the dimensions for the Nielsen
class `Ni(2A, 23A, 23B)` [GM, Theorem B and Remark 4.6].

For a tuple `g` of elements of `M₂₃` with product one that generates a transitive group,
let `G₀ = G ∩ P0` be the even Golay code and `Q = P0/G₀`.  Then

* `0 → H¹par(G₀) → H¹par(P0) → H¹par(Q) → 0` is exact;
* the cup product on `H¹par(P0)` is symmetric and nondegenerate, and
  `dim H¹par(P0) + 46 + ∑ cᵢ = 23 r + 2`, where `cᵢ` is the number of cycles of `gᵢ`
  (Riemann-Hurwitz: `dim H¹par(P0)` is twice the genus);
* the image `W_G` of `H¹par(G₀)` has half the dimension and is its own orthogonal.

For every triple of the Nielsen class `Ni(2A, 23A, 23B)`, the cycle numbers are `15, 1, 1`,
so `dim H¹par(P0) = 8` (genus `4`) and `dim W_G = 4`.

What is proved here is the statement about the monodromy tuple.  The identification of
`H¹par(P0)` with `H¹(X, 𝔽₂) = Jac(X)[2]`, of the cup product with the Weil pairing, and the
Galois equivariance are geometry and are not formalized.
-/
import M23.Golay
import M23.Theta

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode Parabolic Module Nielsen

local notation "𝔽" => ZMod 2

/-! ### The Golay Lagrangian -/

/-- The even Golay code `G₀ = G ∩ P0 = G^⊥`, as a subspace of `P0`. -/
def golay₀ : Submodule 𝔽 (P0 𝔽 23) := even golay

/-- The even Golay code is an `M₂₃`-stable Lagrangian of `P0` for the standard form. -/
theorem golay_lagrangian : IsLagrangian (rep0 M23) dot0 golay₀ :=
  isLagrangian golay_perfect golay_stable

/-- The Golay code is the sum of its even part and the line spanned by `𝟙`. -/
theorem golay_eq_sup : golay = (golay ⊓ P0 𝔽 23) ⊔ Submodule.span 𝔽 {one 𝔽 23} :=
  eq_sup golay_perfect

theorem finrank_golay₀ : finrank 𝔽 golay₀ = 11 := by
  have h1 := golay_lagrangian.two_mul_finrank
  have h2 := finrank_P0 (k := 𝔽) (n := 23) (natCast_ne_zero golay_perfect)
  omega

section tuples

variable {r : ℕ} (g : Fin r → M23)

/-- The subspace `W_G`: the image of `H¹par(G₀)` in `H¹par(P0)`. -/
def WG : Submodule 𝔽 (H1par (rep0 M23) g) := golay_lagrangian.W (g := g)

/-- The cup product on `H¹par(P0)` attached to the standard form. -/
noncomputable def cupP0 : LinearMap.BilinForm 𝔽 (H1par (rep0 M23) g) :=
  cup (rep0 M23) g dot0 golay_lagrangian.invariant

variable (hprod : (List.ofFn g).prod = 1)
  (htrans : ∀ x y, ∃ σ ∈ Subgroup.closure (Set.range fun i => (g i : P23)), σ x = y)
include hprod htrans

theorem tuple_admissible : Admissible (rep0 M23) golay₀ g :=
  admissible golay_perfect golay_stable g hprod htrans

/-- **Result A, exact sequence** [GM, Theorem 4.1(b)]. -/
theorem resultA_exact :
    Function.Injective (H1par.map g golay_lagrangian.subtype_equivariant) ∧
    Function.Exact (H1par.map g golay_lagrangian.subtype_equivariant)
      (H1par.map g golay_lagrangian.mkQ_equivariant) ∧
    Function.Surjective (H1par.map g golay_lagrangian.mkQ_equivariant) :=
  have A := tuple_admissible g hprod htrans
  ⟨golay_lagrangian.sub_injective A, golay_lagrangian.exact A,
    golay_lagrangian.quot_surjective A⟩

/-- **Result A, genus**: `dim H¹par(P0)` is twice the genus given by Riemann-Hurwitz. -/
theorem resultA_genus :
    finrank 𝔽 (H1par (rep0 M23) g) + 46 +
        ∑ i, finrank 𝔽 (LinearMap.ker (permRep 𝔽 23 (g i) - 1)) = r * 23 + 2 :=
  finrank_H1par_P0 golay_perfect golay_stable g hprod htrans

/-- **Result A, dimension** [GM, Theorem 4.1(c)]: `W_G` has half the dimension. -/
theorem resultA_half : 2 * finrank 𝔽 (WG g) = finrank 𝔽 (H1par (rep0 M23) g) := by
  have A := tuple_admissible g hprod htrans
  have h1 := golay_lagrangian.finrank_W A
  have h2 := golay_lagrangian.finrank_H1par_eq A
  unfold WG
  omega

omit hprod htrans in
/-- Poincaré duality: the cup product on `H¹par(P0)` is nondegenerate. -/
theorem cupP0_nondegenerate : (cupP0 g).Nondegenerate :=
  cup_nondegenerate golay_lagrangian.invariant golay_lagrangian.symm golay_lagrangian.nondeg

omit hprod htrans in
/-- The cup product on `H¹par(P0)` is alternating: with `cupP0_nondegenerate`, it is a
symplectic form. -/
theorem cupP0_self (x : H1par (rep0 M23) g) : cupP0 g x x = 0 :=
  PerfectCode.cup_self M23 g golay_lagrangian.invariant x

/-- **Result A, Lagrangian** [GM, Theorem 4.1(c)]: `W_G` is its own orthogonal for the cup
product. -/
theorem resultA_lagrangian : (cupP0 g).orthogonal (WG g) = WG g :=
  golay_lagrangian.orthogonal_W (tuple_admissible g hprod htrans)

end tuples

/-! ### Cycle numbers -/

section cycles

variable (k : Type*) [Field k]

/-- A permutation whose powers act transitively has a line of fixed vectors. -/
theorem finrank_fixed_cycle {σ : P23} (hσ : ∀ x y, ∃ τ ∈ Subgroup.zpowers σ, τ x = y) :
    finrank k (LinearMap.ker (permRep k 23 σ - 1)) = 1 := by
  have h := PermModule.finrank_fixed (k := k) σ (fun _ => ()) (fun _ => ⟨0, rfl⟩)
    (fun _ => rfl) (fun i j _ => hσ i j)
  simpa using h

theorem transitive_of_base {σ : P23} (h : ∀ i, ∃ τ ∈ Subgroup.zpowers σ, τ 0 = i) :
    ∀ x y, ∃ τ ∈ Subgroup.zpowers σ, τ x = y := by
  intro x y
  obtain ⟨a, ha, hax⟩ := h x
  obtain ⟨b, hb, hby⟩ := h y
  refine ⟨b * a⁻¹, mul_mem hb (inv_mem ha), ?_⟩
  rw [← hax, ← Equiv.Perm.mul_apply, inv_mul_cancel_right]
  exact hby

theorem transitive_conj {σ : P23} (hσ : ∀ x y, ∃ τ ∈ Subgroup.zpowers σ, τ x = y) (h : P23) :
    ∀ x y, ∃ τ ∈ Subgroup.zpowers (h * σ * h⁻¹), τ x = y := by
  intro x y
  obtain ⟨τ, hτ, e⟩ := hσ (h⁻¹ x) (h⁻¹ y)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
  refine ⟨h * σ ^ m * h⁻¹, Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [conj_zpow]⟩, ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, mul_inv_cancel]
  rfl

/-- The powers of `g₂` act transitively: `g₂` is a `23`-cycle. -/
theorem g₂_transitive : ∀ x y, ∃ τ ∈ Subgroup.zpowers g₂, τ x = y :=
  transitive_of_base fun i =>
    ⟨g₂ ^ dlog2.getD i 0, Subgroup.pow_mem _ (Subgroup.mem_zpowers g₂) _,
      isDlog_spec (d := g₂) (by rw [code_g₂]; exact dlog2_ok) i⟩

/-- The powers of `g₃` act transitively: `g₃` is a `23`-cycle. -/
theorem g₃_transitive : ∀ x y, ∃ τ ∈ Subgroup.zpowers g₃, τ x = y :=
  transitive_of_base fun i =>
    ⟨g₃⁻¹ ^ dlog3inv.getD i 0,
      Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers g₃)) _,
      isDlog_spec (d := g₃⁻¹) (by rw [code_g₃_inv]; exact dlog3inv_ok) i⟩

/-- The label of the cycle of `g₁` through a point. -/
def label₁ (i : Fin 23) : Fin 15 := Fin.ofNat 15 (cycleLabels1.getD i 0)

theorem label₁_surjective : Function.Surjective label₁ := by decide +kernel

theorem label₁_invariant : ∀ i, label₁ (g₁ i) = label₁ i := by decide +kernel

theorem label₁_orbit : ∀ i j, label₁ i = label₁ j → i = j ∨ g₁ i = j := by decide +kernel

/-- The involution `g₁` has `15` cycles: seven fixed points and eight transpositions. -/
theorem finrank_fixed_g₁ : finrank k (LinearMap.ker (permRep k 23 g₁ - 1)) = 15 := by
  have h := PermModule.finrank_fixed (k := k) g₁ label₁ label₁_surjective label₁_invariant
    (fun i j hij => by
      rcases label₁_orbit i j hij with rfl | e
      · exact ⟨1, one_mem _, rfl⟩
      · exact ⟨g₁, Subgroup.mem_zpowers g₁, e⟩)
  simpa using h

end cycles

/-! ### The Nielsen class `Ni(2A, 23A, 23B)` -/

/-- A triple as a tuple indexed by `Fin 3`. -/
def tuple (t : Triple M23) : Fin 3 → M23 := ![t.a, t.b, t.c]

theorem prod_tuple {t : Triple M23} (h : t.prod = 1) : (List.ofFn (tuple t)).prod = 1 := by
  simpa [tuple, Triple.prod, mul_assoc] using h

section nielsen

variable {t : Triple M23} (ht : t ∈ Ni C2A C23A C23B)
include ht

theorem finrank_fixed_a (k : Type*) [Field k] :
    finrank k (LinearMap.ker (permRep k 23 (t.a : P23) - 1)) = 15 := by
  obtain ⟨h, -, e⟩ := mk_eq_mk_iff.mp ht.1.symm
  have e' : (t.a : P23) = h * g₁ * h⁻¹ := e.symm
  rw [e', finrank_fixed_conj, finrank_fixed_g₁]

theorem b_transitive : ∀ x y, ∃ τ ∈ Subgroup.zpowers (t.b : P23), τ x = y := by
  obtain ⟨h, -, e⟩ := mk_eq_mk_iff.mp ht.2.1.symm
  have e' : (t.b : P23) = h * g₂ * h⁻¹ := e.symm
  rw [e']
  exact transitive_conj g₂_transitive h

theorem c_transitive : ∀ x y, ∃ τ ∈ Subgroup.zpowers (t.c : P23), τ x = y := by
  obtain ⟨h, -, e⟩ := mk_eq_mk_iff.mp ht.2.2.1.symm
  have e' : (t.c : P23) = h * g₃ * h⁻¹ := e.symm
  rw [e']
  exact transitive_conj g₃_transitive h

theorem tuple_transitive :
    ∀ x y, ∃ σ ∈ Subgroup.closure (Set.range fun i => (tuple t i : P23)), σ x = y := by
  intro x y
  obtain ⟨τ, hτ, e⟩ := b_transitive ht x y
  refine ⟨τ, ?_, e⟩
  have hb : (t.b : P23) ∈ Subgroup.closure (Set.range fun i => (tuple t i : P23)) :=
    Subgroup.subset_closure ⟨1, rfl⟩
  exact (Subgroup.zpowers_le.mpr hb) hτ

/-- **Genus 4** [GM, Remark 4.6]: for every triple of the Nielsen class, `H¹par(P0)` has
dimension `8`. -/
theorem finrank_H1par_Ni : finrank 𝔽 (H1par (rep0 M23) (tuple t)) = 8 := by
  have h := resultA_genus (tuple t) (prod_tuple ht.2.2.2.1) (tuple_transitive ht)
  have ha := finrank_fixed_a ht 𝔽
  have hb := finrank_fixed_cycle 𝔽 (b_transitive ht)
  have hc := finrank_fixed_cycle 𝔽 (c_transitive ht)
  rw [Fin.sum_univ_three] at h
  have e0 : ((tuple t 0 : M23) : P23) = t.a := rfl
  have e1 : ((tuple t 1 : M23) : P23) = t.b := rfl
  have e2 : ((tuple t 2 : M23) : P23) = t.c := rfl
  rw [e0, e1, e2, ha, hb, hc] at h
  omega

/-- **The Golay Lagrangian has dimension 4** [GM, Theorem B and Remark 4.6]. -/
theorem finrank_WG_Ni : finrank 𝔽 (WG (tuple t)) = 4 := by
  have h1 := resultA_half (tuple t) (prod_tuple ht.2.2.2.1) (tuple_transitive ht)
  have h2 := finrank_H1par_Ni ht
  omega

/-- For every triple of the Nielsen class, `W_G` is a Lagrangian of the cup product. -/
theorem orthogonal_WG_Ni : (cupP0 (tuple t)).orthogonal (WG (tuple t)) = WG (tuple t) :=
  resultA_lagrangian (tuple t) (prod_tuple ht.2.2.2.1) (tuple_transitive ht)

end nielsen

/-! ### Theta characteristics [GM, Proposition 4.5]

The quadratic refinements of the cup product on `H¹par(P0)` play the role of the theta
characteristics of the curve; see `M23.Theta`. -/

section theta

variable {r : ℕ} (g : Fin r → M23) (hprod : (List.ofFn g).prod = 1)
  (htrans : ∀ x y, ∃ σ ∈ Subgroup.closure (Set.range fun i => (g i : P23)), σ x = y)
include hprod htrans

/-- The cup product has a quadratic refinement that vanishes on `W_G`. -/
theorem exists_theta : ∃ q, Theta.Refines (cupP0 g) q ∧ ∀ w ∈ WG g, q w = 0 := by
  obtain ⟨q, hq⟩ := Theta.exists_refines (cupP0 g) (cupP0_self g)
  obtain ⟨b, hb⟩ := hq.exists_vanishing (cupP0_nondegenerate g)
    (resultA_lagrangian g hprod htrans)
  exact ⟨Theta.shift (cupP0 g) q b, hq.shift b, hb⟩

variable {q : H1par (rep0 M23) g → 𝔽} (hq : Theta.Refines (cupP0 g) q)
  (hW : ∀ w ∈ WG g, q w = 0)
include hq hW

omit hprod htrans hW in
/-- Every refinement is a translate `x ↦ q x + ⟨b, x⟩` of `q`, for a unique `b`. -/
theorem theta_translate {q' : H1par (rep0 M23) g → 𝔽} (hq' : Theta.Refines (cupP0 g) q') :
    ∃! b, q' = Theta.shift (cupP0 g) q b :=
  hq.existsUnique_shift (cupP0_nondegenerate g) hq'

/-- **Proposition 4.5 (a)**: the refinements that vanish on `W_G` are the translates of one
of them by the elements of `W_G`, and they are even. -/
theorem theta_vanishing (b : H1par (rep0 M23) g) :
    (∀ w ∈ WG g, Theta.shift (cupP0 g) q b w = 0) ↔ b ∈ WG g :=
  hq.shift_vanishes_iff (resultA_lagrangian g hprod htrans) hW b

/-- **Parity**: the translate by `b` has sign sum `(-1)^(q b) |W_G|`; it is even exactly when
`q b = 0`. -/
theorem theta_parity [Fintype (H1par (rep0 M23) g)] [Fintype (WG g)]
    (b : H1par (rep0 M23) g) :
    Theta.signSum (Theta.shift (cupP0 g) q b) = Theta.sgn (q b) * Fintype.card (WG g) :=
  hq.signSum_shift (resultA_lagrangian g hprod htrans) hW b

/-- **Proposition 4.5 (b)**: in every other coset of `W_G`, half of the translates are even
and half are odd. -/
theorem theta_coset [Fintype (WG g)] {b : H1par (rep0 M23) g} (hb : b ∉ WG g) :
    ∑ w : WG g, Theta.sgn (q (b + w)) = 0 :=
  hq.sum_coset_eq_zero (resultA_lagrangian g hprod htrans) hW hb

/-- **Proposition 4.5 (b)**: on `W_G` the translate by `b` is the linear form `⟨b, ·⟩`, and
`b ↦ ⟨b, ·⟩` identifies the cosets of `W_G` with the linear forms on `W_G`. -/
theorem theta_linear_forms :
    (∀ b (w : WG g), Theta.shift (cupP0 g) q b w = (cupP0 g).domRestrict₂ (WG g) b w) ∧
    LinearMap.ker ((cupP0 g).domRestrict₂ (WG g)) = WG g ∧
    Function.Surjective ((cupP0 g).domRestrict₂ (WG g)) :=
  ⟨fun b w => Theta.Refines.shift_restrict hW b w,
    hq.ker_domRestrict₂ (resultA_lagrangian g hprod htrans),
    Theta.Refines.surjective_domRestrict₂ (cupP0_nondegenerate g)⟩

end theta

/-- **Genus 4**: for a triple of the Nielsen class, a refinement `q` that vanishes on `W_G`
has `136` zeros and `120` ones.  As `ϑ + b` is even exactly when `q b = 0`, these are the
numbers of even and odd theta characteristics, and the `16` translates by `W_G` are even. -/
theorem theta_count_Ni {t : Triple M23} (ht : t ∈ Ni C2A C23A C23B)
    [Fintype (H1par (rep0 M23) (tuple t))]
    {q : H1par (rep0 M23) (tuple t) → 𝔽} (hq : Theta.Refines (cupP0 (tuple t)) q)
    (hW : ∀ w ∈ WG (tuple t), q w = 0) :
    (Finset.univ.filter fun b => q b = 0).card = 136 ∧
    (Finset.univ.filter fun b => q b ≠ 0).card = 120 := by
  classical
  have hcardV : Fintype.card (H1par (rep0 M23) (tuple t)) = 256 := by
    rw [Module.card_eq_pow_finrank (K := 𝔽), finrank_H1par_Ni ht, ZMod.card]
    norm_num
  have hcardW : Fintype.card (WG (tuple t)) = 16 := by
    rw [Module.card_eq_pow_finrank (K := 𝔽), finrank_WG_Ni ht, ZMod.card]
    norm_num
  have h1 := hq.signSum_eq (orthogonal_WG_Ni ht) hW
  have h2 := Theta.two_mul_card_zeros q
  have h3 : (Finset.univ.filter fun b => q b = 0).card +
      (Finset.univ.filter fun b => q b ≠ 0).card =
        (Finset.univ : Finset (H1par (rep0 M23) (tuple t))).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.card_univ, hcardV] at h3
  rw [h1, hcardV, hcardW] at h2
  constructor <;> omega

/-! ### The triple of Huang et al. -/

/-- The triple `(g₁, g₂, g₃)` of [HJLPPZ]. -/
def hjlppz : Triple M23 := ⟨G₁, G₂, G₃⟩

theorem hjlppz_mem : hjlppz ∈ Ni C2A C23A C23B := by
  refine ⟨rfl, rfl, rfl, Subtype.ext g₁_mul_g₂_mul_g₃, ?_⟩
  apply closure_eq_top_of
  show M23 ≤ Subgroup.closure {g₁, g₂, g₃}
  rw [M23]
  exact Subgroup.closure_mono (by
    rintro x (rfl | rfl)
    · simp
    · simp)

/-- **Result B, dimensions**: for the triple of [HJLPPZ], `H¹par(P0)` has dimension `8`
(genus `4`), and the Golay Lagrangian `W_G` has dimension `4` and is its own orthogonal. -/
theorem resultB_dimensions :
    finrank 𝔽 (H1par (rep0 M23) (tuple hjlppz)) = 8 ∧
    finrank 𝔽 (WG (tuple hjlppz)) = 4 ∧
    (cupP0 (tuple hjlppz)).orthogonal (WG (tuple hjlppz)) = WG (tuple hjlppz) :=
  ⟨finrank_H1par_Ni hjlppz_mem, finrank_WG_Ni hjlppz_mem, orthogonal_WG_Ni hjlppz_mem⟩

end Mathieu
