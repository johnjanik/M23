/-
Real Tate cohomology of the three achiral rows.
The intrinsic groups and the image have different denominators.
The intersection dimension in the image calculation is an explicit
hypothesis here. See gen/achiral_tate.py for a separate finite check.
-/
import M23.ConjCohomology

namespace Mathieu.AchiralTate

open Module Parabolic PermModule Nielsen
local notation "𝔽" => ZMod 2

section Quotients

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- The subspace S viewed inside K, for S ≤ K. -/
def insideEquiv {S K : Submodule 𝔽 V} (h : S ≤ K) :
    S.comap K.subtype ≃ₗ[𝔽] S where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_quot [FiniteDimensional 𝔽 V] {S K : Submodule 𝔽 V} (h : S ≤ K) :
    finrank 𝔽 (K ⧸ S.comap K.subtype) + finrank 𝔽 S = finrank 𝔽 K := by
  have e := Submodule.finrank_quotient_add_finrank (S.comap K.subtype)
  rw [(insideEquiv h).finrank_eq] at e
  exact e

/-- For N = c − 1 in characteristic two, the norm is also N. -/
abbrev TateZero (N : V →ₗ[𝔽] V) (_sq : N ∘ₗ N = 0) :=
  (LinearMap.ker N) ⧸ (LinearMap.range N).comap (LinearMap.ker N).subtype

theorem norm_le (N : V →ₗ[𝔽] V) (sq : N ∘ₗ N = 0) :
    LinearMap.range N ≤ LinearMap.ker N := by
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun sq x

theorem dim_tate [FiniteDimensional 𝔽 V] (N : V →ₗ[𝔽] V) (sq : N ∘ₗ N = 0) :
    finrank 𝔽 (TateZero N sq) =
      finrank 𝔽 (LinearMap.ker N) - finrank 𝔽 (LinearMap.range N) :=
  Nat.eq_sub_of_add_eq (dim_quot (norm_le N sq))

end Quotients

/-- The two intrinsic dimensions, in the order (ambient, Golay). -/
noncomputable def dimensions {i : Fin 7} (hi : π i = i) : ℕ × ℕ :=
  (finrank 𝔽 (TateZero (conjP hi - 1) (conjP_sub_one_sq hi)),
   finrank 𝔽 (TateZero (conjQ hi - 1) (conjQ_sub_one_sq hi)))

private theorem dimensions_of_ranks {i : Fin 7} (hi : π i = i) {a b r s : ℕ}
    (ha : finrank 𝔽 (LinearMap.ker (conjP hi - 1)) = a)
    (hb : finrank 𝔽 (LinearMap.ker (conjQ hi - 1)) = b)
    (hr : finrank 𝔽 (LinearMap.range (conjP hi - 1)) = r)
    (hs : finrank 𝔽 (LinearMap.range (conjQ hi - 1)) = s) :
    dimensions hi = (a - r, b - s) :=
  congrArg₂ Prod.mk
    ((dim_tate _ (conjP_sub_one_sq hi)).trans (congrArg₂ Nat.sub ha hr))
    ((dim_tate _ (conjQ_sub_one_sq hi)).trans (congrArg₂ Nat.sub hb hs))

theorem dimensions_rows :
    dimensions real0 = (0, 0) ∧ dimensions real1 = (2, 2) ∧
    dimensions real4 = (0, 0) := by
  exact ⟨
    dimensions_of_ranks real0 finrank_fixed_conjP.2.1 finrank_fixed_conjQ.2.1
      finrank_range_conj.1.2.1 finrank_range_conj.2.2.1,
    dimensions_of_ranks real1 finrank_fixed_conjP.1 finrank_fixed_conjQ.1
      finrank_range_conj.1.1 finrank_range_conj.2.1,
    dimensions_of_ranks real4 finrank_fixed_conjP.2.2 finrank_fixed_conjQ.2.2
      finrank_range_conj.1.2.2 finrank_range_conj.2.2.2⟩

variable {i : Fin 7}

/-- W ∩ NV as a subspace of W. -/
def ambientNorms (hi : π i = i) : Submodule 𝔽 (WG (tuple (T i))) :=
  (LinearMap.range (conjP hi - 1)).comap (WG (tuple (T i))).subtype

theorem norm_chain (hi : π i = i) :
    LinearMap.range (conjQ hi - 1) ≤ ambientNorms hi ∧
    ambientNorms hi ≤ LinearMap.ker (conjQ hi - 1) := by
  constructor
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.val, rfl⟩
  · intro w hw
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    have hv : w.val ∈ LinearMap.range (conjP hi - 1) := hw
    exact norm_le (conjP hi - 1) (conjP_sub_one_sq hi) hv

/-- Presentation of the image by fixed Golay classes modulo ambient norms. -/
abbrev ImageQuotient (hi : π i = i) :=
  (LinearMap.ker (conjQ hi - 1)) ⧸
    (ambientNorms hi).comap (LinearMap.ker (conjQ hi - 1)).subtype

theorem dim_image (hi : π i = i) :
    finrank 𝔽 (ImageQuotient hi) + finrank 𝔽 (ambientNorms hi) =
      finrank 𝔽 (LinearMap.ker (conjQ hi - 1)) :=
  dim_quot (norm_chain hi).2

private theorem image_zero {x y f r : ℕ} (sum : x + y = f)
    (le : r ≤ y) (hf : f = 2) (hr : r = 2) : x = 0 := by omega

private theorem image_one {x y f : ℕ} (sum : x + y = f)
    (hy : y = 2) (hf : f = 3) : x = 1 := by omega

/-- Only the middle row needs an extra intersection calculation. -/
theorem image_rows_of_intersection
    (h : finrank 𝔽 (ambientNorms real1) = 2) :
    finrank 𝔽 (ImageQuotient real0) = 0 ∧
    finrank 𝔽 (ImageQuotient real1) = 1 ∧
    finrank 𝔽 (ImageQuotient real4) = 0 := by
  exact ⟨image_zero (dim_image real0) (Submodule.finrank_mono (norm_chain real0).1)
      finrank_fixed_conjQ.2.1 finrank_range_conj.2.2.1,
    image_one (dim_image real1) h finrank_fixed_conjQ.1,
    image_zero (dim_image real4) (Submodule.finrank_mono (norm_chain real4).1)
      finrank_fixed_conjQ.2.2 finrank_range_conj.2.2.2⟩

end Mathieu.AchiralTate
