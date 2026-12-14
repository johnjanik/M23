/-
Complex conjugation on the parabolic cohomology of a triple [GM, Theorem 7.2 (iii)].

Let `(g₀, g₁, g₂)` be a triple with product one in a group `Γ`, and let `x ∈ Γ` satisfy

  `x g₀ x⁻¹ = g₀⁻¹`,  `x g₁ x⁻¹ = g₂⁻¹`,  `x g₂ x⁻¹ = g₁⁻¹`.

This is the situation of a cover of the line with three branch points, one real and two
complex conjugate, that is defined over the reals; `x` is the action of complex
conjugation on a real fibre.  Conjugation acts on the fundamental group by
`κ : γ₀ ↦ γ₀⁻¹, γ₁ ↦ γ₂⁻¹, γ₂ ↦ γ₁⁻¹`, and on a cocycle `z` by `z'(γ) = x⁻¹ z(κ γ)`.  In terms
of the tuple `aⱼ = z(γⱼ)` this is

  `Φ(a₀, a₁, a₂) = (-g₀ x⁻¹ a₀, -g₁ x⁻¹ a₂, -g₂ x⁻¹ a₁)`.

This file defines `Φ` (`conjT`), shows that it preserves parabolic cocycles and
coboundaries, and so defines an endomorphism `conjH` of `H¹par`, natural in the module and
an involution when `x² = 1`.  It also contains the two statements of linear algebra used
to compute the dimension of the fixed space from a certificate.
-/
import M23.Cup

namespace Parabolic

open Module

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k Γ V)

/-! ### Real structures -/

/-- `x` is a real structure of the triple `g`. -/
structure IsReal (g : Fin 3 → Γ) (x : Γ) : Prop where
  prod : g 0 * g 1 * g 2 = 1
  h0 : x * g 0 * x⁻¹ = (g 0)⁻¹
  h1 : x * g 1 * x⁻¹ = (g 2)⁻¹
  h2 : x * g 2 * x⁻¹ = (g 1)⁻¹

theorem conj_comm {p q x : Γ} (h : x * p * x⁻¹ = q⁻¹) : x⁻¹ * q = p⁻¹ * x⁻¹ := by
  have hq : q = x * p⁻¹ * x⁻¹ := by
    have := congrArg Inv.inv h
    rw [inv_inv] at this
    rw [← this]
    group
  rw [hq]
  group

theorem mul_inv_mul {p q x : Γ} (h : x * p * x⁻¹ = q⁻¹) : p * x⁻¹ * q = x⁻¹ := by
  rw [mul_assoc, conj_comm h, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The local computation: `-(p x⁻¹)(q u - u) = p (x⁻¹ u) - x⁻¹ u`. -/
theorem neg_apply_sub {p q x : Γ} (h : x * p * x⁻¹ = q⁻¹) (u : V) :
    -(ρ (p * x⁻¹) (ρ q u - u)) = ρ p (ρ x⁻¹ u) - ρ x⁻¹ u := by
  rw [map_sub, ← map_mul_apply, mul_inv_mul h, map_mul_apply]
  abel

section triple

variable (g : Fin 3 → Γ) (x : Γ)

theorem pre_one' : pre g 1 = g 0 := by
  have := pre_succ g (0 : Fin 3)
  simpa using this

theorem pre_two' : pre g 2 = g 0 * g 1 := by
  have := pre_succ g (1 : Fin 3)
  simp only [Fin.val_one] at this
  rw [this, pre_one']

theorem rel_three (c : Fin 3 → V) :
    rel ρ g c = c 0 + ρ (g 0) (c 1) + ρ (g 0 * g 1) (c 2) := by
  rw [rel_apply, Fin.sum_univ_three]
  simp [pre_one', pre_two']

/-- Conjugation on tuples. -/
def conjT : (Fin 3 → V) →ₗ[k] (Fin 3 → V) :=
  LinearMap.pi ![-(ρ (g 0 * x⁻¹) ∘ₗ LinearMap.proj 0), -(ρ (g 1 * x⁻¹) ∘ₗ LinearMap.proj 2),
    -(ρ (g 2 * x⁻¹) ∘ₗ LinearMap.proj 1)]

@[simp] theorem conjT_zero (a : Fin 3 → V) : conjT ρ g x a 0 = -ρ (g 0 * x⁻¹) (a 0) := rfl
@[simp] theorem conjT_one (a : Fin 3 → V) : conjT ρ g x a 1 = -ρ (g 1 * x⁻¹) (a 2) := rfl
@[simp] theorem conjT_two (a : Fin 3 → V) : conjT ρ g x a 2 = -ρ (g 2 * x⁻¹) (a 1) := rfl

variable {g x}

/-- Conjugation of a tuple with primitives `v` has primitives `x⁻¹ v`, permuted. -/
theorem conjT_dif (h : IsReal g x) (v : Fin 3 → V) :
    conjT ρ g x (dif ρ g v) = dif ρ g ![ρ x⁻¹ (v 0), ρ x⁻¹ (v 2), ρ x⁻¹ (v 1)] := by
  funext j
  fin_cases j
  · simpa using neg_apply_sub ρ h.h0 (v 0)
  · simpa using neg_apply_sub ρ h.h1 (v 2)
  · simpa using neg_apply_sub ρ h.h2 (v 1)

/-- Conjugation carries the coboundary of `a` to the coboundary of `x⁻¹ a`. -/
theorem conjT_cob (h : IsReal g x) (a : V) :
    conjT ρ g x (cob ρ g a) = cob ρ g (ρ x⁻¹ a) := by
  rw [← dif_const, conjT_dif ρ h, ← dif_const]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Conjugation and the cocycle relation. -/
theorem rel_conjT (h : IsReal g x) (a : Fin 3 → V) :
    rel ρ g (conjT ρ g x a) = -ρ (g 0 * x⁻¹) (rel ρ g a) := by
  have A0 := conj_comm h.h0
  have A2 := conj_comm h.h2
  have hprod : g 0 * g 1 = (g 2)⁻¹ := eq_inv_of_mul_eq_one_left h.prod
  -- the coefficient of `a 1`
  have E2 : g 0 * g 1 * (g 2 * x⁻¹) = g 0 * x⁻¹ * g 0 := by
    rw [← mul_assoc, h.prod, one_mul, mul_assoc, A0, ← mul_assoc, mul_inv_cancel, one_mul]
  -- the coefficient of `a 2`
  have E1 : g 0 * (g 1 * x⁻¹) = g 0 * x⁻¹ * (g 0 * g 1) := by
    calc g 0 * (g 1 * x⁻¹) = g 0 * g 1 * x⁻¹ := (mul_assoc _ _ _).symm
      _ = (g 2)⁻¹ * x⁻¹ := by rw [hprod]
      _ = x⁻¹ * g 1 := A2.symm
      _ = g 0 * ((g 0)⁻¹ * x⁻¹) * g 1 := by group
      _ = g 0 * (x⁻¹ * g 0) * g 1 := by rw [A0]
      _ = g 0 * x⁻¹ * (g 0 * g 1) := by group
  rw [rel_three, rel_three, conjT_zero, conjT_one, conjT_two, map_neg, map_neg, map_add,
    map_add, ← map_mul_apply ρ (g 0) (g 1 * x⁻¹), ← map_mul_apply ρ (g 0 * g 1) (g 2 * x⁻¹),
    ← map_mul_apply ρ (g 0 * x⁻¹) (g 0), ← map_mul_apply ρ (g 0 * x⁻¹) (g 0 * g 1), E1, E2]
  abel

theorem conjT_mem_Zpar (h : IsReal g x) {a : Fin 3 → V} (ha : a ∈ Zpar ρ g) :
    conjT ρ g x a ∈ Zpar ρ g := by
  obtain ⟨v, rfl⟩ := Zpar_le_range_dif ρ g ha
  have hrel := rel_conjT ρ h (dif ρ g v)
  rw [(mem_Zpar.mp ha).1, map_zero, neg_zero, conjT_dif ρ h] at hrel
  rw [conjT_dif ρ h]
  exact dif_mem_Zpar ρ g hrel

theorem conjT_mem_Bpar (h : IsReal g x) {a : Fin 3 → V} (ha : a ∈ Bpar ρ g) :
    conjT ρ g x a ∈ Bpar ρ g := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨ρ x⁻¹ b, (conjT_cob ρ h b).symm⟩

/-- Conjugation on parabolic cocycles. -/
def conjZ (h : IsReal g x) : Zpar ρ g →ₗ[k] Zpar ρ g :=
  (conjT ρ g x).restrict fun _ ha => conjT_mem_Zpar ρ h ha

@[simp] theorem conjZ_coe (h : IsReal g x) (a : Zpar ρ g) :
    ((conjZ ρ h a : Zpar ρ g) : Fin 3 → V) = conjT ρ g x a := rfl

/-- **Conjugation on parabolic cohomology.** -/
def conjH (h : IsReal g x) : H1par ρ g →ₗ[k] H1par ρ g :=
  Submodule.mapQ _ _ (conjZ ρ h) fun _ ha => conjT_mem_Bpar ρ h ha

theorem conjH_mk (h : IsReal g x) (a : Zpar ρ g) :
    conjH ρ h (Submodule.Quotient.mk a) = Submodule.Quotient.mk (conjZ ρ h a) := rfl

/-- Conjugation is an involution when `x` is. -/
theorem conjT_conjT (h : IsReal g x) (hx : x * x = 1) (a : Fin 3 → V) :
    conjT ρ g x (conjT ρ g x a) = a := by
  have hxx : x⁻¹ * x⁻¹ = 1 := by rw [← mul_inv_rev, hx, inv_one]
  have key : ∀ {p q : Γ}, x * p * x⁻¹ = q⁻¹ → ∀ u : V,
      -(ρ (p * x⁻¹) (-(ρ (q * x⁻¹) u))) = u := by
    intro p q hpq u
    rw [map_neg, neg_neg, ← map_mul_apply, ← mul_assoc, mul_inv_mul hpq, hxx, map_one]
    rfl
  funext j
  fin_cases j
  · exact key h.h0 (a 0)
  · exact key h.h1 (a 1)
  · exact key h.h2 (a 2)

theorem conjH_conjH (h : IsReal g x) (hx : x * x = 1) (c : H1par ρ g) :
    conjH ρ h (conjH ρ h c) = c := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [conjH_mk, conjH_mk]
  congr 1
  exact Subtype.ext (conjT_conjT ρ h hx a)

/-! ### Naturality -/

section natural

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {ρA : Representation k Γ A} {ρB : Representation k Γ B} {ι : A →ₗ[k] B}

theorem conjT_map (hf : Equivariant ρA ρB ι) (a : Fin 3 → A) :
    conjT ρB g x (fun j => ι (a j)) = fun j => ι (conjT ρA g x a j) := by
  funext j
  fin_cases j <;> simp [hf _ _]

/-- Conjugation commutes with the maps induced by equivariant maps. -/
theorem conjH_map (h : IsReal g x) (hf : Equivariant ρA ρB ι) (c : H1par ρA g) :
    conjH ρB h (H1par.map g hf c) = H1par.map g hf (conjH ρA h c) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [H1par.map_mk, conjH_mk, conjH_mk, H1par.map_mk]
  congr 1
  exact Subtype.ext (conjT_map hf a)

theorem dif_map (hf : Equivariant ρA ρB ι) (v : Fin 3 → A) :
    dif ρB g (fun j => ι (v j)) = fun j => ι (dif ρA g v j) := by
  funext j
  simp [hf _ _]

theorem cob_map (hf : Equivariant ρA ρB ι) (a : A) :
    cob ρB g (ι a) = fun j => ι (cob ρA g a j) := by
  funext j
  simp [hf _ _]

/-- A class with primitives in the image of an injective equivariant map lies in the image
of the map on cohomology. -/
theorem mk_dif_mem_range (hf : Equivariant ρA ρB ι) (hinj : Function.Injective ι)
    (v : Fin 3 → A) (h : dif ρB g (fun j => ι (v j)) ∈ Zpar ρB g) :
    (Submodule.Quotient.mk ⟨_, h⟩ : H1par ρB g) ∈ LinearMap.range (H1par.map g hf) := by
  have hz : dif ρA g v ∈ Zpar ρA g := by
    refine dif_mem_Zpar ρA g (hinj ?_)
    have h1 := (mem_Zpar.mp h).1
    rw [dif_map hf, rel_map g hf] at h1
    rw [h1, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
  rw [H1par.map_mk]
  congr 1
  exact Subtype.ext (dif_map hf v).symm

/-- The image of the cohomology of a submodule is stable under conjugation. -/
theorem conjH_mem_range (h : IsReal g x) (hf : Equivariant ρA ρB ι) {c : H1par ρB g}
    (hc : c ∈ LinearMap.range (H1par.map g hf)) :
    conjH ρB h c ∈ LinearMap.range (H1par.map g hf) := by
  obtain ⟨a, rfl⟩ := hc
  exact ⟨conjH ρA h a, (conjH_map h hf a).symm⟩

end natural

end triple

/-! ### Independence of classes -/

/-- Classes of cocycles are linearly independent when there are linear forms on tuples,
vanishing on coboundaries, that are dual to them. -/
theorem linearIndependent_mk {r : ℕ} {g : Fin r → Γ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → Zpar ρ g) (Λ : ι → ((Fin r → V) →ₗ[k] k))
    (hB : ∀ j, ∀ c ∈ Bpar ρ g, Λ j c = 0)
    (hΛ : ∀ i j, Λ j (z i : Fin r → V) = if i = j then 1 else 0) :
    LinearIndependent k (fun i => (Submodule.Quotient.mk (z i) : H1par ρ g)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h1 : (Submodule.Quotient.mk (∑ i, c i • z i) : H1par ρ g) = 0 := by
    rw [← hc]
    simp only [← Submodule.mkQ_apply, map_sum, map_smul]
  rw [H1par.mk_eq_zero] at h1
  have h2 := hB j _ h1
  rw [Submodule.coe_sum, map_sum] at h2
  simp only [Submodule.coe_smul, map_smul, hΛ, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  exact h2

end Parabolic

/-! ### Kernel and image from independent vectors -/

namespace Parabolic

open Module

/-- Let `E : M → N` be a linear map on a space of dimension `m + n`.  If `m` independent
vectors lie in the kernel, and the images of `n` vectors are independent, then the kernel
has dimension `m` and the image has dimension `n`. -/
theorem finrank_ker_range {k : Type*} [Field k] {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k M] (E : M →ₗ[k] N) {m n : ℕ}
    (hdim : finrank k M = m + n) (u : Fin m → M) (hu : LinearIndependent k u)
    (hu0 : ∀ i, E (u i) = 0) (y : Fin n → M) (hy : LinearIndependent k (fun i => E (y i))) :
    finrank k (LinearMap.ker E) = m ∧ finrank k (LinearMap.range E) = n := by
  have h1 : m ≤ finrank k (LinearMap.ker E) := by
    let u' : Fin m → LinearMap.ker E := fun i => ⟨u i, hu0 i⟩
    have hu' : LinearIndependent k u' :=
      LinearIndependent.of_comp (LinearMap.ker E).subtype hu
    simpa using hu'.fintype_card_le_finrank
  have h2 : n ≤ finrank k (LinearMap.range E) := by
    let y' : Fin n → LinearMap.range E := fun i => ⟨E (y i), ⟨y i, rfl⟩⟩
    have hy' : LinearIndependent k y' :=
      LinearIndependent.of_comp (LinearMap.range E).subtype hy
    simpa using hy'.fintype_card_le_finrank
  have h3 := LinearMap.finrank_range_add_finrank_ker E
  omega

/-- The same for the restriction of an endomorphism `Φ` to a stable subspace `S`, with
`E = Φ - 1`: vectors of `S` fixed by `Φ`, and vectors of `S` whose images under `Φ - 1`
are independent. -/
theorem finrank_fixed_restrict {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
    (Φ : M →ₗ[k] M) (S : Submodule k M) [FiniteDimensional k S] (hS : ∀ c ∈ S, Φ c ∈ S)
    {m n : ℕ} (hdim : finrank k S = m + n)
    (u : Fin m → M) (huS : ∀ i, u i ∈ S) (hu : LinearIndependent k u)
    (hu0 : ∀ i, Φ (u i) = u i)
    (w : Fin n → M) (hwS : ∀ i, w i ∈ S) (hw : LinearIndependent k fun i => Φ (w i) - w i) :
    finrank k (LinearMap.ker (Φ.restrict hS - 1)) = m ∧
      finrank k (LinearMap.range (Φ.restrict hS - 1)) = n := by
  refine finrank_ker_range (Φ.restrict hS - 1) hdim (fun i => ⟨u i, huS i⟩)
    (LinearIndependent.of_comp S.subtype hu) (fun i => Subtype.ext ?_)
    (fun i => ⟨w i, hwS i⟩) (LinearIndependent.of_comp S.subtype ?_)
  · simp [hu0 i]
  · convert hw using 1
    funext i
    rfl

end Parabolic
