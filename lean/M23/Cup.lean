/-
The cup product on parabolic cohomology.

Let `B` be a bilinear form on `V` that is invariant under the group.  For two cocycles
`z`, `z'` of `Π = ⟨γ₀, …, γ_{r-1} | γ₀ ⋯ γ_{r-1} = 1⟩` the cup product is the 2-cocycle
`ζ (α, β) = B (z α) (α • z' β)`.  When `z` is parabolic, `z (γ i) = g i (v i) - v i`, the
restriction of `ζ` to the `i`-th puncture is the coboundary of `f i = B (v i) (z' ·)`, so
`(ζ, f)` is a relative 2-cocycle of the sphere with `r` holes, and its value on the
fundamental class is

  `⟨z, z'⟩ = ∑ j, B (z (γ₀ ⋯ γ_{j-1})) (g₀ ⋯ g_{j-1} • z' (γ j)) - ∑ i, B (v i) (z' (γ i))`.

This formula is the definition used here (`cup0`).  The file proves, for every tuple with
product one:

* the value does not depend on the choice of the `v i`, and vanishes when either cocycle
  is a coboundary, so there is a pairing `cup` on `H1par`;
* if `B` is symmetric and nondegenerate, `cup` is nondegenerate (Poincaré duality for
  parabolic cohomology), `cup_nondegenerate`;
* the pairing vanishes on the image of `H1par` of an invariant subspace on which `B`
  vanishes, `cup_eq_zero_of_isotropic`.
-/
import M23.Parabolic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Parabolic

open Module

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k Γ V)
variable {r : ℕ} (g : Fin r → Γ)

/-! ### Primitives -/

/-- `v ↦ (g i (v i) - v i)`: the tuple of local coboundaries of a tuple of vectors. -/
def dif : (Fin r → V) →ₗ[k] (Fin r → V) :=
  LinearMap.pi fun i => (ρ (g i) - 1) ∘ₗ LinearMap.proj i

@[simp] theorem dif_apply (v : Fin r → V) (i : Fin r) :
    dif ρ g v i = ρ (g i) (v i) - v i := by
  simp [dif]

theorem dif_const (a : V) : dif ρ g (fun _ => a) = cob ρ g a :=
  funext fun i => by simp

theorem dif_mem_Zpar {v : Fin r → V} (h : rel ρ g (dif ρ g v) = 0) : dif ρ g v ∈ Zpar ρ g :=
  mem_Zpar.mpr ⟨h, fun i => ⟨v i, (dif_apply ρ g v i).symm⟩⟩

theorem Zpar_le_range_dif : Zpar ρ g ≤ LinearMap.range (dif ρ g) := by
  intro c hc
  obtain ⟨_, h⟩ := mem_Zpar.mp hc
  choose v hv using h
  exact ⟨v, funext fun i => by rw [dif_apply, hv]⟩

/-- The `j`-th entry of a tuple, or zero, as a linear map. -/
def ext0L (j : ℕ) : (Fin r → V) →ₗ[k] V :=
  if h : j < r then LinearMap.proj ⟨j, h⟩ else 0

theorem ext0L_apply (c : Fin r → V) (j : ℕ) : ext0L (k := k) j c = ext0 c j := by
  unfold ext0L ext0
  split <;> simp

/-- The partial sums as linear maps. -/
def partL (m : ℕ) : (Fin r → V) →ₗ[k] V :=
  ∑ j ∈ Finset.range m, ρ (pre g j) ∘ₗ ext0L j

theorem partL_apply (m : ℕ) (c : Fin r → V) : partL ρ g m c = part ρ g c m := by
  simp [partL, part, ext0L_apply]

theorem part_zero_tuple (m : ℕ) : part ρ g (0 : Fin r → V) m = 0 := by
  rw [← partL_apply, map_zero]

theorem part_succ_sub (c : Fin r → V) (j : ℕ) :
    part ρ g c (j + 1) - part ρ g c j = ρ (pre g j) (ext0 c j) := by
  rw [part_succ, add_sub_cancel_left]

/-! ### The pairing on tuples -/

variable (B : LinearMap.BilinForm k V)

/-- The cup product of the parabolic cocycle with primitives `v` and the cocycle `c'`. -/
def cup0 : (Fin r → V) →ₗ[k] (Fin r → V) →ₗ[k] k :=
  (∑ j ∈ Finset.range r,
      B.compl₁₂ (partL ρ g j ∘ₗ dif ρ g) (partL ρ g (j + 1) - partL ρ g j)) -
    ∑ i : Fin r, B.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

theorem cup0_apply (v c' : Fin r → V) :
    cup0 ρ g B v c' =
      ∑ j ∈ Finset.range r,
          B (part ρ g (dif ρ g v) j) (part ρ g c' (j + 1) - part ρ g c' j) -
        ∑ i : Fin r, B (v i) (c' i) := by
  simp [cup0, partL_apply, LinearMap.sum_apply]

/-- The formula of the introduction. -/
theorem cup0_apply' (v c' : Fin r → V) :
    cup0 ρ g B v c' =
      ∑ j : Fin r, B (part ρ g (dif ρ g v) j) (ρ (pre g j) (c' j)) -
        ∑ i : Fin r, B (v i) (c' i) := by
  rw [cup0_apply,
    ← Fin.sum_univ_eq_sum_range
      (fun j => B (part ρ g (dif ρ g v) j) (part ρ g c' (j + 1) - part ρ g c' j)) r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part_succ_sub, ext0_coe]

/-- Summation by parts. -/
theorem cup_sum_adjoint (v c' : Fin r → V) :
    ∑ j ∈ Finset.range r,
        B (part ρ g (dif ρ g v) j) (part ρ g c' (j + 1) - part ρ g c' j) =
      B (part ρ g (dif ρ g v) r) (part ρ g c' r) -
        ∑ i : Fin r, B (ρ (pre g i) (ρ (g i) (v i) - v i)) (part ρ g c' (i + 1)) := by
  have h1 := Finset.sum_range_sub
    (fun m => B (part ρ g (dif ρ g v) m) (part ρ g c' m)) r
  simp only [part_zero, map_zero, sub_zero] at h1
  rw [← h1,
    ← Fin.sum_univ_eq_sum_range
      (fun j => B (part ρ g (dif ρ g v) (j + 1)) (part ρ g c' (j + 1)) -
        B (part ρ g (dif ρ g v) j) (part ρ g c' j)) r,
    ← Fin.sum_univ_eq_sum_range
      (fun j => B (part ρ g (dif ρ g v) j) (part ρ g c' (j + 1) - part ρ g c' j)) r,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part_succ' ρ g (dif ρ g v), dif_apply, map_sub, LinearMap.map_add₂]
  abel

variable {ρ g B}

/-! ### Independence of the choices -/

/-- Primitives fixed by the `g i` pair to zero with parabolic tuples. -/
theorem cup0_of_fixed (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) {v : Fin r → V}
    (hv : ∀ i, ρ (g i) (v i) = v i) {c' : Fin r → V}
    (hc' : ∀ i, ∃ x, ρ (g i) x - x = c' i) : cup0 ρ g B v c' = 0 := by
  have h0 : dif ρ g v = 0 := funext fun i => by simp [hv i]
  rw [cup0_apply, h0]
  simp only [part_zero_tuple, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, zero_sub,
    neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨x, hx⟩ := hc' i
  rw [← hx, map_sub, sub_eq_zero]
  conv_lhs => rw [← hv i]
  exact hB _ _ _

/-- A coboundary pairs to zero with every cocycle. -/
theorem cup0_const (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) (a : V) {c' : Fin r → V}
    (hrel : rel ρ g c' = 0) : cup0 ρ g B (fun _ => a) c' = 0 := by
  rw [cup0_apply, dif_const]
  have h1 : ∀ j ∈ Finset.range r,
      B (part ρ g (cob ρ g a) j) (part ρ g c' (j + 1) - part ρ g c' j) =
        B a (ext0 c' j) - B a (part ρ g c' (j + 1) - part ρ g c' j) := by
    intro j hj
    rw [part_cob ρ g a (Finset.mem_range.mp hj).le, LinearMap.map_sub₂]
    congr 1
    rw [part_succ_sub, hB]
  have h2 : ∑ j ∈ Finset.range r, B a (part ρ g c' (j + 1) - part ρ g c' j) = 0 := by
    rw [← map_sum, Finset.sum_range_sub (fun m => part ρ g c' m) r, ← rel_eq_part, hrel,
      part_zero, sub_zero, map_zero]
  have h3 : ∑ j ∈ Finset.range r, B a (ext0 c' j) = ∑ i : Fin r, B a (c' i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => B a (ext0 c' j)) r]
    simp [ext0_coe]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, h2, h3, sub_zero, sub_self]

/-- Every parabolic cocycle pairs to zero with a coboundary. -/
theorem cup0_cob (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v)
    {v : Fin r → V} (hrel : rel ρ g (dif ρ g v) = 0) (a' : V) :
    cup0 ρ g B v (cob ρ g a') = 0 := by
  rw [cup0_apply, cup_sum_adjoint, ← rel_eq_part, hrel, map_zero, LinearMap.zero_apply,
    zero_sub]
  have h1 : ∀ i : Fin r,
      B (ρ (pre g i) (ρ (g i) (v i) - v i)) (part ρ g (cob ρ g a') (i + 1)) =
        B (v i) a' - B (v i) (ρ (g i) a') - B (ρ (pre g i) (ρ (g i) (v i) - v i)) a' := by
    intro i
    rw [part_cob ρ g a' (Nat.succ_le_of_lt i.isLt), pre_succ, map_mul_apply, map_sub,
      hB, map_sub, LinearMap.sub_apply, hB]
  have h2 : ∑ i : Fin r, B (ρ (pre g i) (ρ (g i) (v i) - v i)) a' = 0 := by
    have := congrArg (fun x => B x a') hrel
    simp only [rel_apply, map_sum, LinearMap.sum_apply, dif_apply, map_zero,
      LinearMap.zero_apply] at this
    exact this
  have h3 : ∀ i : Fin r, B (v i) (cob ρ g a' i) = B (v i) (ρ (g i) a') - B (v i) a' := by
    intro i
    rw [cob_apply, map_sub]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h3 i]
  simp only [Finset.sum_sub_distrib, h2]
  abel

/-! ### The pairing on cohomology -/

variable (ρ g)

/-- A linear choice of primitives of parabolic cocycles. -/
noncomputable def sec : Zpar ρ g →ₗ[k] (Fin r → V) :=
  (Classical.choose ((dif ρ g).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _))) ∘ₗ Submodule.inclusion (Zpar_le_range_dif ρ g)

theorem dif_sec (c : Zpar ρ g) : dif ρ g (sec ρ g c) = c := by
  have h := Classical.choose_spec ((dif ρ g).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _))
  have h2 := congrArg Subtype.val
    (LinearMap.congr_fun h (Submodule.inclusion (Zpar_le_range_dif ρ g) c))
  exact h2

variable (B)

/-- The pairing on parabolic cocycles. -/
noncomputable def cupZ : Zpar ρ g →ₗ[k] Zpar ρ g →ₗ[k] k :=
  (cup0 ρ g B).compl₁₂ (sec ρ g) (Zpar ρ g).subtype

variable {ρ g B}

/-- The pairing can be computed with any primitives. -/
theorem cupZ_eq (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) (c c' : Zpar ρ g)
    {v : Fin r → V} (hv : dif ρ g v = c) : cupZ ρ g B c c' = cup0 ρ g B v c' := by
  have h1 : cup0 ρ g B (sec ρ g c - v) c' = 0 := by
    refine cup0_of_fixed hB (fun i => ?_) (mem_Zpar.mp c'.2).2
    have := congrFun ((dif_sec ρ g c).trans hv.symm) i
    rw [dif_apply, dif_apply] at this
    rw [Pi.sub_apply, map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact this
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1

variable (ρ g B)

/-- **The cup product** on parabolic cohomology. -/
noncomputable def cup (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) :
    LinearMap.BilinForm k (H1par ρ g) :=
  LinearMap.liftQ₂ _ _ (cupZ ρ g B)
    (by
      intro c hc
      obtain ⟨a, ha⟩ := hc
      ext c'
      rw [cupZ_eq hB c c' ((dif_const ρ g a).trans ha)]
      exact cup0_const hB a (mem_Zpar.mp c'.2).1)
    (by
      intro c' hc'
      obtain ⟨a', ha'⟩ := hc'
      ext c
      have ha'' : cob ρ g a' = (c' : Fin r → V) := ha'
      show cup0 ρ g B (sec ρ g c) (c' : Fin r → V) = 0
      rw [← ha'']
      refine cup0_cob hB ?_ a'
      rw [dif_sec]
      exact (mem_Zpar.mp c.2).1)

variable {ρ g B}

theorem cup_mk (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v)
    (c c' : Zpar ρ g) {v : Fin r → V} (hv : dif ρ g v = c) :
    cup ρ g B hB (Submodule.Quotient.mk c) (Submodule.Quotient.mk c') = cup0 ρ g B v c' :=
  cupZ_eq hB c c' hv

/-! ### Poincaré duality -/

theorem sum_single {M : Type*} [AddCommMonoid M] (i : Fin r) (x : V) (F : Fin r → V → M)
    (hF : ∀ j, F j 0 = 0) : ∑ j, F j ((Pi.single i x : Fin r → V) j) = F i x := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, hF]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- For a cocycle `c'` the pairing is a sum of terms each of which involves one primitive. -/
theorem cup0_adjoint {c' : Fin r → V} (hrel : rel ρ g c' = 0) (v : Fin r → V) :
    cup0 ρ g B v c' =
      -∑ i : Fin r,
        (B (ρ (pre g i) (ρ (g i) (v i) - v i)) (part ρ g c' (i + 1)) + B (v i) (c' i)) := by
  rw [cup0_apply, cup_sum_adjoint, ← rel_eq_part ρ g c', hrel, map_zero, zero_sub,
    Finset.sum_add_distrib]
  abel

/-- **Poincaré duality**, one side: a class that pairs to zero with every class is zero. -/
theorem cup_separatingRight [FiniteDimensional k V]
    (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) (hsymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (cup ρ g B hB).SeparatingRight := by
  intro y hy
  obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [H1par.mk_eq_zero]
  have hrel : rel ρ g (c' : Fin r → V) = 0 := (mem_Zpar.mp c'.2).1
  -- the pairing with `c'` vanishes on all primitives of cocycles
  have key : ∀ v : Fin r → V, rel ρ g (dif ρ g v) = 0 → cup0 ρ g B v c' = 0 := by
    intro v hv
    have := hy (Submodule.Quotient.mk ⟨dif ρ g v, dif_mem_Zpar ρ g hv⟩)
    rwa [cup_mk hB _ c' rfl] at this
  -- hence it factors through `rel ∘ dif`
  have hlam : (cup0 ρ g B).flip c' ∈ (LinearMap.ker (rel ρ g ∘ₗ dif ρ g)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact key v hv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hlam
  obtain ⟨μ, hμ⟩ := hlam
  obtain ⟨u, hu⟩ : ∃ u : V, ∀ x, B u x = μ x :=
    ⟨(B.toDual hnd).symm μ, fun x => LinearMap.BilinForm.apply_toDual_symm_apply μ x⟩
  have hfac : ∀ v : Fin r → V, B u (rel ρ g (dif ρ g v)) = cup0 ρ g B v c' := by
    intro v
    rw [hu]
    exact LinearMap.congr_fun hμ v
  -- evaluate on tuples with one nonzero entry
  have star : ∀ (i : Fin r) (x : V),
      B (ρ (pre g i) (ρ (g i) x - x)) (part ρ g c' (i + 1) + u) + B x ((c' : Fin r → V) i) =
        0 := by
    intro i x
    have h := hfac (Pi.single i x)
    have e1 : rel ρ g (dif ρ g (Pi.single i x)) = ρ (pre g i) (ρ (g i) x - x) := by
      rw [rel_apply]
      simp only [dif_apply]
      exact sum_single i x (fun j y => ρ (pre g j) (ρ (g j) y - y)) (by simp)
    have e2 : ∑ j : Fin r,
        (B (ρ (pre g j) (ρ (g j) ((Pi.single i x : Fin r → V) j) -
            (Pi.single i x : Fin r → V) j)) (part ρ g c' (j + 1)) +
          B ((Pi.single i x : Fin r → V) j) ((c' : Fin r → V) j)) =
        B (ρ (pre g i) (ρ (g i) x - x)) (part ρ g c' (i + 1)) + B x ((c' : Fin r → V) i) :=
      sum_single i x
        (fun j y => B (ρ (pre g j) (ρ (g j) y - y)) (part ρ g c' (j + 1)) +
          B y ((c' : Fin r → V) j)) (by simp)
    rw [cup0_adjoint hrel, e1, e2] at h
    rw [map_add]
    linear_combination hsymm.eq (ρ (pre g i) (ρ (g i) x - x)) u + h
  -- so `c'` is the coboundary of `u`
  have step : ∀ i : Fin r, part ρ g c' i = ρ (pre g i) u - u →
      (c' : Fin r → V) i = ρ (g i) u - u := by
    intro i hi
    have e1 : part ρ g c' (i + 1) + u = ρ (pre g i) (u + (c' : Fin r → V) i) := by
      rw [part_succ', hi, map_add]
      abel
    have e2 : ∀ x, B (ρ (g i) x) (u + (c' : Fin r → V) i - ρ (g i) u) = 0 := by
      intro x
      have h0 := star i x
      rw [e1, hB] at h0
      simp only [map_sub, map_add, LinearMap.sub_apply] at h0 ⊢
      linear_combination h0 - hB (g i) x u
    have e3 : u + (c' : Fin r → V) i - ρ (g i) u = 0 := by
      refine hnd.2 _ fun y => ?_
      have h := e2 (ρ (g i)⁻¹ y)
      have e : ρ (g i) (ρ (g i)⁻¹ y) = y := by
        rw [← map_mul_apply, mul_inv_cancel, map_one]
        rfl
      rwa [e] at h
    rw [← sub_eq_zero, ← e3]
    abel
  have hpart : ∀ m ≤ r, part ρ g c' m = ρ (pre g m) u - u := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h : m < r := hm
      have hi := ih h.le
      have hc := step ⟨m, h⟩ hi
      have e := part_succ' ρ g (c' : Fin r → V) ⟨m, h⟩
      have e' := pre_succ g ⟨m, h⟩
      simp only at e e' hc
      rw [e, hi, hc, e', map_mul_apply, map_sub]
      abel
  exact mem_Bpar.mpr ⟨u, fun i => (step i (hpart i i.isLt.le)).symm⟩

/-- **Poincaré duality** for parabolic cohomology: if `B` is symmetric and nondegenerate,
so is the cup product. -/
theorem cup_nondegenerate [FiniteDimensional k V]
    (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) (hsymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (cup ρ g B hB).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingRight (cup_separatingRight hB hsymm hnd)

/-! ### Isotropic subspaces -/

theorem part_mem {A : Submodule k V} (hA : ∀ γ, A ≤ A.comap (ρ γ)) {c : Fin r → V}
    (hc : ∀ i, c i ∈ A) (m : ℕ) : part ρ g c m ∈ A := by
  refine Submodule.sum_mem _ fun j _ => hA _ ?_
  unfold ext0
  split
  · exact hc _
  · exact Submodule.zero_mem _

/-- The cup product of two classes with values in an invariant subspace on which `B`
vanishes is zero. -/
theorem cup_eq_zero_of_isotropic (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v)
    {A : Submodule k V} (hA : ∀ γ, A ≤ A.comap (ρ γ)) (hiso : ∀ a ∈ A, ∀ a' ∈ A, B a a' = 0)
    {c c' : Zpar ρ g} (hc : ∀ i, ∃ a ∈ A, ρ (g i) a - a = (c : Fin r → V) i)
    (hc' : ∀ i, (c' : Fin r → V) i ∈ A) :
    cup ρ g B hB (Submodule.Quotient.mk c) (Submodule.Quotient.mk c') = 0 := by
  choose v hvA hv using hc
  rw [cup_mk hB c c' (v := v) (funext fun i => by rw [dif_apply, hv]), cup0_apply']
  have h1 : ∀ i, dif ρ g v i ∈ A := fun i => by
    rw [dif_apply]
    exact A.sub_mem (hA _ (hvA i)) (hvA i)
  have s1 : ∑ j : Fin r, B (part ρ g (dif ρ g v) j) (ρ (pre g j) ((c' : Fin r → V) j)) = 0 :=
    Finset.sum_eq_zero fun j _ => hiso _ (part_mem hA h1 j) _ (hA _ (hc' j))
  have s2 : ∑ i : Fin r, B (v i) ((c' : Fin r → V) i) = 0 :=
    Finset.sum_eq_zero fun i _ => hiso _ (hvA i) _ (hc' i)
  rw [s1, s2, sub_zero]

/-! ### Quadratic refinements -/

section refinement

variable (q : V → k) (hq : ∀ u v, q (u + v) = q u + q v + B u v)
  (hinv : ∀ γ v, q (ρ γ v) = q v)
include hq

theorem refinement_zero : q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, map_zero] at h
  exact left_eq_add.mp h

theorem refinement_symm (u v : V) : B u v = B v u := by
  have h1 := hq u v
  have h2 := hq v u
  rw [add_comm v u, h1] at h2
  have h3 : q u + q v + B u v = q u + q v + B v u := by rw [h2]; ring
  exact add_left_cancel h3

include hinv

/-- The value of the refinement on a partial sum. -/
theorem refinement_part (c : Fin r → V) (m : ℕ) :
    q (part ρ g c m) = ∑ j ∈ Finset.range m, q (ext0 c j) +
      ∑ j ∈ Finset.range m, B (part ρ g c j) (ρ (pre g j) (ext0 c j)) := by
  induction m with
  | zero =>
    rw [part_zero, Finset.sum_range_zero, Finset.sum_range_zero, add_zero]
    exact refinement_zero q hq
  | succ m ih =>
    rw [part_succ, hq, hinv, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- If `B` is the polar form of an invariant function `q`, that is
`q (u + v) = q u + q v + B u v`, the cup product of a parabolic cocycle with itself is
zero. -/
theorem cup0_self {v : Fin r → V} (hrel : rel ρ g (dif ρ g v) = 0) :
    cup0 ρ g B v (dif ρ g v) = 0 := by
  have hpart := refinement_part (g := g) q hq hinv (dif ρ g v) r
  rw [← rel_eq_part, hrel, refinement_zero q hq,
    ← Fin.sum_univ_eq_sum_range (fun j => q (ext0 (dif ρ g v) j)) r,
    ← Fin.sum_univ_eq_sum_range
      (fun j => B (part ρ g (dif ρ g v) j) (ρ (pre g j) (ext0 (dif ρ g v) j))) r] at hpart
  simp only [ext0_coe] at hpart
  have hloc : ∀ i : Fin r, q (dif ρ g v i) = B (v i) (v i) - B (ρ (g i) (v i)) (v i) := by
    intro i
    have h := hq (ρ (g i) (v i) - v i) (v i)
    rw [sub_add_cancel, hinv, map_sub, LinearMap.sub_apply] at h
    rw [dif_apply]
    linear_combination -h
  rw [cup0_apply']
  have e : ∑ j : Fin r, B (part ρ g (dif ρ g v) j) (ρ (pre g j) (dif ρ g v j)) =
      -∑ j : Fin r, q (dif ρ g v j) := by
    linear_combination -hpart
  rw [e, Finset.sum_congr rfl fun i _ => hloc i, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dif_apply, map_sub, refinement_symm q hq (v i) (ρ (g i) (v i))]
  ring

/-- **The cup product is alternating** when the form on the coefficients is the polar form
of an invariant function. -/
theorem cup_self (hB : ∀ γ u v, B (ρ γ u) (ρ γ v) = B u v) (x : H1par ρ g) :
    cup ρ g B hB x x = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, hv⟩ := Zpar_le_range_dif ρ g c.2
  rw [cup_mk hB c c hv, ← hv]
  refine cup0_self q hq hinv ?_
  rw [hv]
  exact (mem_Zpar.mp c.2).1

end refinement

end Parabolic
