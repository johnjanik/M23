/-
Parabolic cohomology of a tuple with product one.

Let `Γ` be a group acting linearly on a vector space `V`, and let `g = (g₀, …, g_{r-1})`
be a tuple in `Γ` with `g₀ ⋯ g_{r-1} = 1`.  The tuple is the monodromy of a local system
on the sphere with `r` punctures, whose fundamental group is
`Π = ⟨γ₀, …, γ_{r-1} | γ₀ ⋯ γ_{r-1} = 1⟩`.  A 1-cocycle `z : Π → V`
(`z (αβ) = z α + α • z β`) is determined by the tuple `c i = z (γ i)`, and a tuple comes
from a cocycle exactly when

  `c₀ + g₀ c₁ + g₀ g₁ c₂ + ⋯ + g₀ ⋯ g_{r-2} c_{r-1} = 0`.

The cocycle is a coboundary when `c i = g i a - a` for one vector `a`, and it is
*parabolic* when each `c i` lies in the image of `g i - 1`, that is, when its restriction
to each puncture is a coboundary.  The quotient

  `H1par = parabolic cocycles / coboundaries`

is the cohomology `H¹(ℙ¹, j_* 𝓥)` of the middle extension of the local system
[GM, Section 9].  This file contains

* the definition (`Zpar`, `Bpar`, `H1par`), for tuples of any length;
* the short exact sequence of `H1par` attached to a short exact sequence of
  representations that is exact on the invariants of each `g i` (`H1par.map_injective`,
  `H1par.exact`, `H1par.map_surjective`);
* the dimension formula (`finrank_H1par`).

The papers use right modules; here the group acts on the left.  A right module becomes a
left module by `γ • v = v · γ⁻¹`, and a right cocycle `z` becomes the left cocycle
`γ ↦ z (γ⁻¹)`, so the two conventions give the same groups.

[GM] J. A. Janik, The Golay code and the arithmetic of the Mathieu M23 cover.
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic

namespace Parabolic

open Module

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]

/-! ### Prefix products -/

section Pre

variable {r : ℕ} (g : Fin r → Γ)

/-- The product of the first `j` entries of a tuple. -/
def pre (j : ℕ) : Γ := ((List.ofFn g).take j).prod

@[simp] theorem pre_zero : pre g 0 = 1 := by simp [pre]

theorem pre_succ (j : Fin r) : pre g (j + 1) = pre g j * g j := by
  unfold pre
  rw [List.prod_take_succ _ _ (by simp)]
  simp

theorem pre_length : pre g r = (List.ofFn g).prod := by
  unfold pre
  rw [List.take_of_length_le (by simp)]

end Pre

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k Γ V)
variable {r : ℕ} (g : Fin r → Γ)

/-! ### Cocycles and coboundaries -/

/-- A tuple of vectors continued by zero. -/
def ext0 (c : Fin r → V) (j : ℕ) : V := if h : j < r then c ⟨j, h⟩ else 0

theorem ext0_coe (c : Fin r → V) (i : Fin r) : ext0 c (i : ℕ) = c i := by
  simp [ext0]

/-- The partial sums `c₀ + g₀ c₁ + ⋯ + g₀ ⋯ g_{m-2} c_{m-1}`: the value of the cocycle on
`γ₀ ⋯ γ_{m-1}`. -/
def part (c : Fin r → V) (m : ℕ) : V := ∑ j ∈ Finset.range m, ρ (pre g j) (ext0 c j)

@[simp] theorem part_zero (c : Fin r → V) : part ρ g c 0 = 0 := by simp [part]

theorem part_succ (c : Fin r → V) (m : ℕ) :
    part ρ g c (m + 1) = part ρ g c m + ρ (pre g m) (ext0 c m) := by
  simp [part, Finset.sum_range_succ]

theorem part_succ' (c : Fin r → V) (i : Fin r) :
    part ρ g c (i + 1) = part ρ g c i + ρ (pre g i) (c i) := by
  rw [part_succ, ext0_coe]

/-- The relation `c ↦ c₀ + g₀ c₁ + ⋯ + g₀ ⋯ g_{r-2} c_{r-1}`. -/
def rel : (Fin r → V) →ₗ[k] V := ∑ i : Fin r, ρ (pre g i) ∘ₗ LinearMap.proj i

theorem rel_apply (c : Fin r → V) : rel ρ g c = ∑ i : Fin r, ρ (pre g i) (c i) := by
  simp [rel]

theorem rel_eq_part (c : Fin r → V) : rel ρ g c = part ρ g c r := by
  rw [rel_apply, part, ← Fin.sum_univ_eq_sum_range (fun j => ρ (pre g j) (ext0 c j)) r]
  simp [ext0_coe]

/-- The coboundary of a vector: `a ↦ (g i a - a)`. -/
def cob : V →ₗ[k] (Fin r → V) := LinearMap.pi fun i => ρ (g i) - 1

@[simp] theorem cob_apply (a : V) (i : Fin r) : cob ρ g a i = ρ (g i) a - a := by
  simp [cob]

/-- Parabolic cocycles: tuples that satisfy the relation and whose `i`-th entry lies in the
image of `g i - 1`. -/
def Zpar : Submodule k (Fin r → V) :=
  LinearMap.ker (rel ρ g) ⊓ Submodule.pi Set.univ fun i => LinearMap.range (ρ (g i) - 1)

/-- Coboundaries. -/
def Bpar : Submodule k (Fin r → V) := LinearMap.range (cob ρ g)

variable {ρ g}

theorem mem_Zpar {c : Fin r → V} :
    c ∈ Zpar ρ g ↔ rel ρ g c = 0 ∧ ∀ i, ∃ v, ρ (g i) v - v = c i := by
  simp [Zpar, Submodule.mem_pi]

theorem mem_Bpar {c : Fin r → V} : c ∈ Bpar ρ g ↔ ∃ a, ∀ i, ρ (g i) a - a = c i := by
  simp only [Bpar, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun i => (cob_apply ρ g a i).symm⟩
  · rintro ⟨a, h⟩
    exact ⟨a, funext fun i => by rw [cob_apply, h]⟩

variable (ρ g)

theorem map_mul_apply (a b : Γ) (v : V) : ρ (a * b) v = ρ a (ρ b v) := by
  rw [map_mul]
  rfl

/-- The partial sums of a coboundary telescope. -/
theorem part_cob (a : V) {m : ℕ} (hm : m ≤ r) :
    part ρ g (cob ρ g a) m = ρ (pre g m) a - a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : m < r := hm
    have h1 := part_succ' ρ g (cob ρ g a) ⟨m, h⟩
    have h2 := pre_succ g ⟨m, h⟩
    simp only [cob_apply] at h1 h2
    rw [h1, ih (Nat.le_of_succ_le hm), h2, map_mul_apply, map_sub]
    abel

/-- Coboundaries satisfy the relation when the tuple has product one. -/
theorem rel_cob (hg : (List.ofFn g).prod = 1) (a : V) : rel ρ g (cob ρ g a) = 0 := by
  rw [rel_eq_part, part_cob ρ g a le_rfl, pre_length, hg, map_one]
  simp

theorem Bpar_le_Zpar (hg : (List.ofFn g).prod = 1) : Bpar ρ g ≤ Zpar ρ g := by
  rintro c ⟨a, rfl⟩
  exact mem_Zpar.mpr ⟨rel_cob ρ g hg a, fun i => ⟨a, (cob_apply ρ g a i).symm⟩⟩

/-- Parabolic cohomology: parabolic cocycles modulo coboundaries. -/
abbrev H1par : Type _ := ↥(Zpar ρ g) ⧸ (Bpar ρ g).submoduleOf (Zpar ρ g)

/-! ### Coinvariants -/

/-- If `V` is spanned by the images of the `g i - 1` (no coinvariants), every vector is the
value of the relation on a tuple whose entries lie in those images. -/
theorem exists_rel_eq (hco : ⨆ i, LinearMap.range (ρ (g i) - 1) = ⊤) (x : V) :
    ∃ c : Fin r → V, (∀ i, c i ∈ LinearMap.range (ρ (g i) - 1)) ∧ rel ρ g c = x := by
  let M : Submodule k V :=
    Submodule.map (rel ρ g) (Submodule.pi Set.univ fun i => LinearMap.range (ρ (g i) - 1))
  suffices h : x ∈ M by
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, fun i => hc i (Set.mem_univ i), rfl⟩
  -- the twisted images lie in `M`
  have h1 : ∀ (i : Fin r) (u : V), ρ (pre g i) (ρ (g i) u - u) ∈ M := by
    intro i u
    refine ⟨Pi.single i (ρ (g i) u - u), fun j _ => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        exact ⟨u, by simp⟩
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [rel_apply, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, map_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  -- hence so do the vectors `p u - u` for the prefix products `p`
  have h2 : ∀ m ≤ r, ∀ u : V, ρ (pre g m) u - u ∈ M := by
    intro m
    induction m with
    | zero => intro _ u; simp
    | succ m ih =>
      intro hm u
      have h : m < r := hm
      have e := pre_succ g ⟨m, h⟩
      simp only at e
      have := M.add_mem (h1 ⟨m, h⟩ u) (ih (Nat.le_of_succ_le hm) u)
      rw [e, map_mul_apply]
      convert this using 1
      rw [map_sub]
      abel
  -- and therefore the images themselves
  have h3 : ⨆ i, LinearMap.range (ρ (g i) - 1) ≤ M := by
    refine iSup_le fun i => ?_
    rintro y ⟨v, rfl⟩
    have e : (ρ (g i) - 1) v = ρ (g i) v - v := by simp
    rw [e]
    have := M.sub_mem (h1 i v) (h2 i i.isLt.le (ρ (g i) v - v))
    convert this using 1
    abel
  exact h3 (hco ▸ Submodule.mem_top)

/-! ### The dimension formula -/

section Dimension

variable [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem cob_injective (hinv : ∀ v, (∀ i, ρ (g i) v = v) → v = 0) :
    Function.Injective (cob ρ g) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine hinv v fun i => ?_
  have := congrFun hv i
  rw [cob_apply] at this
  exact sub_eq_zero.mp this

omit [FiniteDimensional k V] in
theorem finrank_Bpar (hinv : ∀ v, (∀ i, ρ (g i) v = v) → v = 0) :
    finrank k (Bpar ρ g) = finrank k V :=
  LinearMap.finrank_range_of_inj (cob_injective ρ g hinv)

/-- The inclusion of the product of the images of the `g i - 1` in the space of tuples. -/
def incl : ((i : Fin r) → LinearMap.range (ρ (g i) - 1)) →ₗ[k] (Fin r → V) :=
  LinearMap.pi fun i => (LinearMap.range (ρ (g i) - 1)).subtype ∘ₗ LinearMap.proj i

omit [FiniteDimensional k V] in
@[simp] theorem incl_apply (c : (i : Fin r) → LinearMap.range (ρ (g i) - 1)) (i : Fin r) :
    incl ρ g c i = c i := by
  simp [incl]

omit [FiniteDimensional k V] in
theorem incl_injective : Function.Injective (incl ρ g) := by
  intro c c' h
  funext i
  exact Subtype.ext (by simpa using congrFun h i)

omit [FiniteDimensional k V] in
theorem Zpar_eq_map :
    Zpar ρ g = (LinearMap.ker (rel ρ g ∘ₗ incl ρ g)).map (incl ρ g) := by
  ext c
  simp only [Zpar, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, Submodule.mem_map, LinearMap.comp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨c i, h2 i⟩, ?_, ?_⟩
    · have : incl ρ g (fun i => ⟨c i, h2 i⟩) = c := funext fun i => by simp
      rw [this, h1]
    · exact funext fun i => by simp
  · rintro ⟨c', h1, rfl⟩
    exact ⟨h1, fun i => by rw [incl_apply]; exact (c' i).2⟩

theorem finrank_Zpar (hco : ⨆ i, LinearMap.range (ρ (g i) - 1) = ⊤) :
    finrank k (Zpar ρ g) + finrank k V =
      ∑ i, finrank k (LinearMap.range (ρ (g i) - 1)) := by
  have h1 : finrank k (Zpar ρ g) = finrank k (LinearMap.ker (rel ρ g ∘ₗ incl ρ g)) := by
    rw [Zpar_eq_map]
    exact (Submodule.equivMapOfInjective _ (incl_injective ρ g) _).finrank_eq.symm
  have h2 : LinearMap.range (rel ρ g ∘ₗ incl ρ g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc, rfl⟩ := exists_rel_eq ρ g hco x
    refine ⟨fun i => ⟨c i, hc i⟩, ?_⟩
    have : incl ρ g (fun i => ⟨c i, hc i⟩) = c := funext fun i => by simp
    rw [LinearMap.comp_apply, this]
  have h3 := LinearMap.finrank_range_add_finrank_ker (rel ρ g ∘ₗ incl ρ g)
  rw [h2, finrank_top, Module.finrank_pi_fintype] at h3
  rw [h1, ← h3, add_comm]

/-- **The dimension formula.**  If `V` has no invariants and no coinvariants under the
group generated by the tuple, then
`dim H1par = (r - 2) dim V - ∑ i, dim V^{g i}`. -/
theorem finrank_H1par (hg : (List.ofFn g).prod = 1)
    (hinv : ∀ v, (∀ i, ρ (g i) v = v) → v = 0)
    (hco : ⨆ i, LinearMap.range (ρ (g i) - 1) = ⊤) :
    finrank k (H1par ρ g) + 2 * finrank k V + ∑ i, finrank k (LinearMap.ker (ρ (g i) - 1)) =
      r * finrank k V := by
  have h1 : finrank k (H1par ρ g) + finrank k ((Bpar ρ g).submoduleOf (Zpar ρ g)) =
      finrank k (Zpar ρ g) := Submodule.finrank_quotient_add_finrank _
  have h2 : finrank k ((Bpar ρ g).submoduleOf (Zpar ρ g)) = finrank k (Bpar ρ g) :=
    (Submodule.submoduleOfEquivOfLe (Bpar_le_Zpar ρ g hg)).finrank_eq
  have h3 := finrank_Bpar ρ g hinv
  have h4 := finrank_Zpar ρ g hco
  have h5 : ∑ i : Fin r, (finrank k (LinearMap.range (ρ (g i) - 1)) +
      finrank k (LinearMap.ker (ρ (g i) - 1))) = r * finrank k V := by
    rw [Finset.sum_congr rfl fun i _ => LinearMap.finrank_range_add_finrank_ker (ρ (g i) - 1)]
    simp
  rw [Finset.sum_add_distrib] at h5
  omega

end Dimension

/-! ### Maps and the exact sequence -/

section Exact

variable {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]
variable {ρA : Representation k Γ A} {ρB : Representation k Γ B} {ρC : Representation k Γ C}

/-- A linear map that commutes with the action of the group. -/
def Equivariant (ρA : Representation k Γ A) (ρB : Representation k Γ B) (f : A →ₗ[k] B) :
    Prop :=
  ∀ γ a, f (ρA γ a) = ρB γ (f a)

variable {ι : A →ₗ[k] B} {π : B →ₗ[k] C}

theorem rel_map (hf : Equivariant ρA ρB ι) (a : Fin r → A) :
    rel ρB g (fun i => ι (a i)) = ι (rel ρA g a) := by
  simp only [rel_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hf _ _).symm

theorem map_mem_Zpar (hf : Equivariant ρA ρB ι) {a : Fin r → A} (ha : a ∈ Zpar ρA g) :
    (fun i => ι (a i)) ∈ Zpar ρB g := by
  rw [mem_Zpar] at ha ⊢
  refine ⟨by rw [rel_map g hf, ha.1, map_zero], fun i => ?_⟩
  obtain ⟨v, hv⟩ := ha.2 i
  exact ⟨ι v, by rw [← hf, ← map_sub, hv]⟩

theorem map_mem_Bpar (hf : Equivariant ρA ρB ι) {a : Fin r → A} (ha : a ∈ Bpar ρA g) :
    (fun i => ι (a i)) ∈ Bpar ρB g := by
  rw [mem_Bpar] at ha ⊢
  obtain ⟨x, hx⟩ := ha
  exact ⟨ι x, fun i => by rw [← hf, ← map_sub, hx]⟩

/-- A cocycle with values in `A` that becomes a coboundary in `B` is a coboundary, when
`C` has no invariants. -/
theorem inj_core (hι : Equivariant ρA ρB ι) (hπ : Equivariant ρB ρC π)
    (hinj : Function.Injective ι) (hex : Function.Exact ι π)
    (hC : ∀ c, (∀ i, ρC (g i) c = c) → c = 0)
    {a : Fin r → A} (h : (fun i => ι (a i)) ∈ Bpar ρB g) : a ∈ Bpar ρA g := by
  rw [mem_Bpar] at h ⊢
  obtain ⟨b, hb⟩ := h
  have h0 : π b = 0 := by
    refine hC _ fun i => ?_
    have : π (ρB (g i) b - b) = 0 := by
      rw [hb i]
      exact hex.apply_apply_eq_zero (a i)
    rw [map_sub, hπ] at this
    exact sub_eq_zero.mp this
  obtain ⟨a', rfl⟩ := (hex b).mp h0
  refine ⟨a', fun i => hinj ?_⟩
  rw [map_sub, hι, hb i]

/-- A parabolic cocycle of `B` whose image in `C` is a coboundary differs by a coboundary
from a parabolic cocycle of `A`.  This is where exactness on the invariants of each `g i`
is used. -/
theorem mid_core (hι : Equivariant ρA ρB ι) (hπ : Equivariant ρB ρC π)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π) (hex : Function.Exact ι π)
    (hg : (List.ofFn g).prod = 1)
    (hloc : ∀ i c, ρC (g i) c = c → ∃ b, ρB (g i) b = b ∧ π b = c)
    {b : Fin r → B} (hb : b ∈ Zpar ρB g) (h : (fun i => π (b i)) ∈ Bpar ρC g) :
    ∃ a ∈ Zpar ρA g, (fun i => b i - ι (a i)) ∈ Bpar ρB g := by
  rw [mem_Zpar] at hb
  obtain ⟨hrel, hpar⟩ := hb
  obtain ⟨c, hc⟩ := mem_Bpar.mp h
  obtain ⟨b0, rfl⟩ := hsurj c
  have h1 : ∀ i, π (b i - (ρB (g i) b0 - b0)) = 0 := by
    intro i
    rw [map_sub, map_sub, hπ, hc i, sub_self]
  choose a ha using fun i => (hex _).mp (h1 i)
  refine ⟨a, mem_Zpar.mpr ⟨?_, fun i => ?_⟩, mem_Bpar.mpr ⟨b0, fun i => ?_⟩⟩
  · apply hinj
    rw [← rel_map g hι, map_zero]
    have : (fun i => ι (a i)) = b - cob ρB g b0 := by
      funext i
      rw [ha i]
      simp
    rw [this, map_sub, hrel, rel_cob ρB g hg, sub_zero]
  · obtain ⟨v, hv⟩ := hpar i
    have e : ι (a i) = ρB (g i) (v - b0) - (v - b0) := by
      rw [ha i, ← hv, map_sub]
      abel
    have hfix : ρC (g i) (π (v - b0)) = π (v - b0) := by
      have : π (ρB (g i) (v - b0) - (v - b0)) = 0 := by
        rw [← e]
        exact hex.apply_apply_eq_zero _
      rw [map_sub, hπ] at this
      exact sub_eq_zero.mp this
    obtain ⟨w0, hw0, hπw0⟩ := hloc i _ hfix
    obtain ⟨a', ha'⟩ := (hex (v - b0 - w0)).mp (by rw [map_sub, hπw0, sub_self])
    refine ⟨a', hinj ?_⟩
    rw [map_sub, hι, ha', e, map_sub (ρB (g i)) (v - b0) w0, hw0]
    abel
  · rw [ha i]
    abel

/-- Every parabolic cocycle of `C` lifts to a parabolic cocycle of `B`, when `A` has no
coinvariants. -/
theorem surj_core (hι : Equivariant ρA ρB ι) (hπ : Equivariant ρB ρC π)
    (hsurj : Function.Surjective π) (hex : Function.Exact ι π)
    (hA : ⨆ i, LinearMap.range (ρA (g i) - 1) = ⊤)
    {c : Fin r → C} (hc : c ∈ Zpar ρC g) : ∃ b ∈ Zpar ρB g, (fun i => π (b i)) = c := by
  rw [mem_Zpar] at hc
  obtain ⟨hrel, hpar⟩ := hc
  choose c' hc' using hpar
  choose b' hb' using fun i => hsurj (c' i)
  have hπb0 : (fun i => π (ρB (g i) (b' i) - b' i)) = c := by
    funext i
    rw [map_sub, hπ, hb', hc']
  have h1 : π (rel ρB g fun i => ρB (g i) (b' i) - b' i) = 0 := by
    rw [← rel_map g hπ, hπb0, hrel]
  obtain ⟨a0, ha0⟩ := (hex _).mp h1
  obtain ⟨a, ha, harel⟩ := exists_rel_eq ρA g hA a0
  choose a' ha' using ha
  have e : ∀ i, ρA (g i) (a' i) - a' i = a i := fun i => by simpa using ha' i
  refine ⟨fun i => ρB (g i) (b' i) - b' i - ι (a i), mem_Zpar.mpr ⟨?_, fun i => ?_⟩, ?_⟩
  · have : (fun i => ρB (g i) (b' i) - b' i - ι (a i)) =
        (fun i => ρB (g i) (b' i) - b' i) - fun i => ι (a i) := rfl
    rw [this, map_sub, rel_map g hι, harel, ha0, sub_self]
  · refine ⟨b' i - ι (a' i), ?_⟩
    rw [map_sub, ← hι, sub_sub_sub_comm, ← map_sub, e]
  · funext i
    simp only
    rw [map_sub, hex.apply_apply_eq_zero, sub_zero]
    exact congrFun hπb0 i

/-- The map on parabolic cocycles induced by an equivariant map. -/
def Zpar.map (hf : Equivariant ρA ρB ι) : Zpar ρA g →ₗ[k] Zpar ρB g :=
  (ι.compLeft (Fin r)).restrict fun _ ha => map_mem_Zpar g hf ha

@[simp] theorem Zpar.map_coe (hf : Equivariant ρA ρB ι) (a : Zpar ρA g) :
    ((Zpar.map g hf a : Zpar ρB g) : Fin r → B) = fun i => ι ((a : Fin r → A) i) := rfl

/-- The map on parabolic cohomology induced by an equivariant map. -/
def H1par.map (hf : Equivariant ρA ρB ι) : H1par ρA g →ₗ[k] H1par ρB g :=
  Submodule.mapQ _ _ (Zpar.map g hf) fun _ ha => map_mem_Bpar g hf ha

theorem H1par.map_mk (hf : Equivariant ρA ρB ι) (a : Zpar ρA g) :
    H1par.map g hf (Submodule.Quotient.mk a) = Submodule.Quotient.mk (Zpar.map g hf a) := rfl

theorem H1par.mk_eq_zero {a : Zpar ρA g} :
    (Submodule.Quotient.mk a : H1par ρA g) = 0 ↔ (a : Fin r → A) ∈ Bpar ρA g :=
  Submodule.Quotient.mk_eq_zero _

/-- **Exactness on the left.** -/
theorem H1par.map_injective (hι : Equivariant ρA ρB ι) (hπ : Equivariant ρB ρC π)
    (hinj : Function.Injective ι) (hex : Function.Exact ι π)
    (hC : ∀ c, (∀ i, ρC (g i) c = c) → c = 0) :
    Function.Injective (H1par.map g hι) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [H1par.map_mk, H1par.mk_eq_zero, H1par.mk_eq_zero]
  exact inj_core g hι hπ hinj hex hC

/-- **Exactness in the middle.** -/
theorem H1par.exact (hι : Equivariant ρA ρB ι) (hπ : Equivariant ρB ρC π)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π) (hex : Function.Exact ι π)
    (hg : (List.ofFn g).prod = 1)
    (hloc : ∀ i c, ρC (g i) c = c → ∃ b, ρB (g i) b = b ∧ π b = c) :
    Function.Exact (H1par.map g hι) (H1par.map g hπ) := by
  intro y
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [H1par.map_mk, H1par.mk_eq_zero]
  constructor
  · intro h
    obtain ⟨a, ha, hab⟩ := mid_core g hι hπ hinj hsurj hex hg hloc b.2 h
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    rw [H1par.map_mk, Submodule.Quotient.eq]
    show (fun i => ι (a i)) - (b : Fin r → B) ∈ Bpar ρB g
    have : (fun i => ι (a i)) - (b : Fin r → B) = -(fun i => (b : Fin r → B) i - ι (a i)) := by
      funext i
      simp
    rw [this]
    exact Submodule.neg_mem _ hab
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [H1par.map_mk, Submodule.Quotient.eq] at hx
    have hx' : (fun i => ι ((a : Fin r → A) i)) - (b : Fin r → B) ∈ Bpar ρB g := hx
    have h2 := map_mem_Bpar g hπ hx'
    have : (fun i => π (((fun i => ι ((a : Fin r → A) i)) - (b : Fin r → B)) i)) =
        -(fun i => π ((b : Fin r → B) i)) := by
      funext i
      simp [hex.apply_apply_eq_zero]
    rw [this] at h2
    simpa using Submodule.neg_mem _ h2

/-- **Exactness on the right.** -/
theorem H1par.map_surjective (hι : Equivariant ρA ρB ι) (hπ : Equivariant ρB ρC π)
    (hsurj : Function.Surjective π) (hex : Function.Exact ι π)
    (hA : ⨆ i, LinearMap.range (ρA (g i) - 1) = ⊤) :
    Function.Surjective (H1par.map g hπ) := by
  intro y
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b, hb, hbc⟩ := surj_core g hι hπ hsurj hex hA c.2
  refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, ?_⟩
  rw [H1par.map_mk]
  congr 1
  exact Subtype.ext hbc

end Exact

end Parabolic
