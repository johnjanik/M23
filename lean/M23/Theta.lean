/-
Quadratic refinements of a symplectic form over `𝔽₂` with a Lagrangian: the linear algebra
of [GM, Proposition 4.5] (theta characteristics).

Let `B` be a nondegenerate bilinear form on a finite-dimensional `𝔽₂`-space `V`, and `W` a
subspace with `W^⊥ = W`.  A function `q : V → 𝔽₂` *refines* `B` when
`q (u + v) = q u + q v + B u v`.  On a curve, `V = Jac[2]`, `B` is the Weil pairing and the
refinements are the theta characteristics `ϑ`, with `q_ϑ (a) = h⁰(ϑ + a) - h⁰(ϑ)`; the
translate `ϑ + b` has the form `shift B q b`.  The parity of `ϑ` is the Arf invariant of
`q_ϑ`, which is read off the sign sum `∑ (-1)^(q x)`: it is `+ 2^g` for even and `- 2^g` for
odd characteristics.

This file proves:

* refinements exist when `B` is alternating (`exists_refines`), and any two differ by a
  unique translation (`Refines.existsUnique_shift`);
* some refinement vanishes on `W` (`Refines.exists_vanishing`); if `q` does, then
  `shift B q b` vanishes on `W` exactly when `b ∈ W` (`Refines.shift_vanishes_iff`):
  the refinements vanishing on `W` form one coset of `W`;
* if `q` vanishes on `W`, its sign sum is `|W|` (`Refines.signSum_eq`), so it is even, and
  the sign sum of `shift B q b` is `(-1)^(q b) |W|` (`Refines.signSum_shift`);
* in a coset `b + W` with `b ∉ W`, half of the translates are even and half are odd
  (`Refines.sum_coset_eq_zero`);
* the restriction of `shift B q b` to `W` is the linear form `B b`, and `b ↦ B b|_W`
  induces an isomorphism from `V/W` to the dual of `W` (`Refines.ker_domRestrict₂`,
  `surjective_domRestrict₂`).
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Theta

open Module

local notation "𝔽" => ZMod 2

/-- The sign `(-1)^a`. -/
def sgn (a : 𝔽) : ℤ := if a = 0 then 1 else -1

theorem sgn_add : ∀ a b : 𝔽, sgn (a + b) = sgn a * sgn b := by decide

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

@[simp] theorem sgn_one : sgn 1 = -1 := rfl

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- `q` is a quadratic refinement of `B`. -/
def Refines (B : LinearMap.BilinForm 𝔽 V) (q : V → 𝔽) : Prop :=
  ∀ u v, q (u + v) = q u + q v + B u v

/-- The translate of a function by a vector: `x ↦ q x + B b x`. -/
def shift (B : LinearMap.BilinForm 𝔽 V) (q : V → 𝔽) (b : V) : V → 𝔽 := fun x => q x + B b x

/-- The sign sum `∑ (-1)^(q x)`. -/
def signSum [Fintype V] (q : V → 𝔽) : ℤ := ∑ x, sgn (q x)

variable {B : LinearMap.BilinForm 𝔽 V} {q : V → 𝔽}

/-! ### Existence -/

/-- An alternating form over `𝔽₂` on a finite-dimensional space has a quadratic
refinement. -/
theorem exists_refines [FiniteDimensional 𝔽 V] (B : LinearMap.BilinForm 𝔽 V)
    (halt : ∀ x, B x x = 0) : ∃ q, Refines B q := by
  have hsymm : ∀ u v, B u v = B v u := by
    intro u v
    have h := halt (u + v)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    have h2 : B v u + B v u = 0 := CharTwo.add_self_eq_zero _
    linear_combination h - h2
  let b := Module.finBasis 𝔽 V
  let M : Matrix (Fin (finrank 𝔽 V)) (Fin (finrank 𝔽 V)) 𝔽 :=
    fun i j => if i < j then B (b i) (b j) else 0
  let C : LinearMap.BilinForm 𝔽 V := Matrix.toBilin b M
  have hC : ∀ i j, C (b i) (b j) = M i j := fun i j => by
    rw [← LinearMap.BilinForm.toMatrix_apply b C i j, LinearMap.BilinForm.toMatrix_toBilin]
  have key : C + C.flip = B := by
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply, hC, hC]
    show (if i < j then B (b i) (b j) else 0) + (if j < i then B (b j) (b i) else 0) = _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt.mpr hij.le]
    · subst hij
      simp [halt]
    · simp only [hij, not_lt.mpr hij.le, ite_true, ite_false, zero_add]
      exact hsymm _ _
  refine ⟨fun x => C x x, fun u v => ?_⟩
  have h := LinearMap.congr_fun (LinearMap.congr_fun key u) v
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply] at h
  show C (u + v) (u + v) = C u u + C v v + B u v
  rw [← h]
  simp only [map_add, LinearMap.add_apply]
  ring

namespace Refines

variable (h : Refines B q)
include h

theorem map_zero : q 0 = 0 := by
  have h0 := h 0 0
  simp only [add_zero, _root_.map_zero] at h0
  exact left_eq_add.mp h0

theorem symm (u v : V) : B u v = B v u := by
  have h1 := h u v
  have h2 := h v u
  rw [add_comm v u, h1] at h2
  have h3 : q u + q v + B u v = q u + q v + B v u := by rw [h2]; ring
  exact add_left_cancel h3

/-- A form with a refinement is alternating. -/
theorem self (u : V) : B u u = 0 := by
  have h1 := h u u
  rw [ZModModule.add_self, h.map_zero, CharTwo.add_self_eq_zero, zero_add] at h1
  exact h1.symm

theorem shift (b : V) : Refines B (shift B q b) := by
  intro u v
  simp only [Theta.shift, map_add, h u v]
  ring

/-- Translation in terms of `q`: on theta characteristics, `q_{ϑ + b} (x) = q_ϑ (x + b) +
q_ϑ (b)`. -/
theorem shift_apply (b x : V) : Theta.shift B q b x = q (x + b) + q b := by
  have h1 := h x b
  have h2 : q b + q b = 0 := CharTwo.add_self_eq_zero _
  unfold Theta.shift
  rw [h1, h.symm b x]
  linear_combination -h2

/-- Any two refinements differ by a unique translation. -/
theorem existsUnique_shift [FiniteDimensional 𝔽 V] (hnd : B.Nondegenerate) {q' : V → 𝔽}
    (h' : Refines B q') : ∃! b, q' = Theta.shift B q b := by
  let d : V →+ 𝔽 := AddMonoidHom.mk' (fun x => q' x - q x) (fun u v => by
    show q' (u + v) - q (u + v) = q' u - q u + (q' v - q v)
    rw [h' u v, h u v]
    ring)
  let f : V →ₗ[𝔽] 𝔽 := AddMonoidHom.toZModLinearMap 2 d
  have hf : ∀ x, f x = q' x - q x := fun x => rfl
  refine ⟨(B.toDual hnd).symm f, ?_, ?_⟩
  · funext x
    show q' x = q x + B ((B.toDual hnd).symm f) x
    rw [LinearMap.BilinForm.apply_toDual_symm_apply, hf]
    ring
  · intro b hb
    apply (B.toDual hnd).injective
    rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.BilinForm.toDual_def, hf, hb]
    show B b x = q x + B b x - q x
    ring

variable {W : Submodule 𝔽 V}

omit h in
/-- `B` vanishes on a subspace contained in its orthogonal. -/
theorem isotropic (hW : B.orthogonal W = W) {w w' : V} (hw : w ∈ W) (hw' : w' ∈ W) :
    B w w' = 0 := by
  have h1 : w' ∈ B.orthogonal W := by rw [hW]; exact hw'
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp h1 w hw

omit h in
theorem mem_iff (hsymm : ∀ u v, B u v = B v u) (hW : B.orthogonal W = W) (b : V) :
    b ∈ W ↔ ∀ w ∈ W, B b w = 0 := by
  have h1 : b ∈ B.orthogonal W ↔ ∀ w ∈ W, B w b = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff
  rw [hW] at h1
  rw [h1]
  exact forall₂_congr fun w _ => by rw [hsymm]

/-- The refinements that vanish on `W` are the translates of one of them by the elements of
`W`. -/
theorem shift_vanishes_iff (hW : B.orthogonal W = W) (hq : ∀ w ∈ W, q w = 0) (b : V) :
    (∀ w ∈ W, Theta.shift B q b w = 0) ↔ b ∈ W := by
  rw [mem_iff h.symm hW]
  refine forall₂_congr fun w hw => ?_
  unfold Theta.shift
  rw [hq w hw, zero_add]

/-- Some translate of a refinement vanishes on `W`. -/
theorem exists_vanishing [FiniteDimensional 𝔽 V] (hnd : B.Nondegenerate)
    (hW : B.orthogonal W = W) : ∃ b, ∀ w ∈ W, Theta.shift B q b w = 0 := by
  let d : W →+ 𝔽 := AddMonoidHom.mk' (fun w => q w) (fun u v => by
    show q ((u : V) + (v : V)) = q u + q v
    rw [h u v, isotropic hW u.2 v.2, add_zero])
  let f : W →ₗ[𝔽] 𝔽 := AddMonoidHom.toZModLinearMap 2 d
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine ⟨(B.toDual hnd).symm F, fun w hw => ?_⟩
  have h1 : F w = q w := LinearMap.congr_fun hF ⟨w, hw⟩
  show q w + B ((B.toDual hnd).symm F) w = 0
  rw [LinearMap.BilinForm.apply_toDual_symm_apply, h1]
  exact CharTwo.add_self_eq_zero _

/-! ### Linear forms on `W` -/

omit h in
/-- On `W`, the translate by `b` of a refinement vanishing on `W` is the linear form
`B b`. -/
theorem shift_restrict (hq : ∀ w ∈ W, q w = 0) (b : V) (w : W) :
    Theta.shift B q b w = B.domRestrict₂ W b w := by
  show q w + B b w = B b w
  rw [hq w w.2, zero_add]

theorem ker_domRestrict₂ (hW : B.orthogonal W = W) :
    LinearMap.ker (B.domRestrict₂ W) = W := by
  ext b
  rw [LinearMap.mem_ker, mem_iff h.symm hW]
  constructor
  · intro hb w hw
    exact LinearMap.congr_fun hb ⟨w, hw⟩
  · intro hb
    exact LinearMap.ext fun w => hb w w.2

omit h in
theorem surjective_domRestrict₂ [FiniteDimensional 𝔽 V] (hnd : B.Nondegenerate) :
    Function.Surjective (B.domRestrict₂ W) := by
  intro f
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine ⟨(B.toDual hnd).symm F, LinearMap.ext fun w => ?_⟩
  show B ((B.toDual hnd).symm F) w = f w
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  exact LinearMap.congr_fun hF w

/-! ### Sign sums -/

section count

variable [Fintype V] [Fintype W]

omit h [Fintype V] in
/-- A nonzero linear form takes each value equally often. -/
theorem sum_sgn_eq_zero (f : W →ₗ[𝔽] 𝔽) (hf : f ≠ 0) : ∑ w : W, sgn (f w) = 0 := by
  obtain ⟨w0, hw0⟩ : ∃ w0, f w0 ≠ 0 := by
    by_contra hcon
    exact hf (LinearMap.ext fun w => by_contra fun hw => hcon ⟨w, hw⟩)
  have h1 : f w0 = 1 := by
    have key : ∀ a : 𝔽, a ≠ 0 → a = 1 := by decide
    exact key _ hw0
  have h2 := Fintype.sum_equiv (Equiv.addRight w0) (fun w => sgn (f (w + w0)))
    (fun w => sgn (f w)) (fun w => rfl)
  have h3 : ∑ w : W, sgn (f (w + w0)) = -∑ w : W, sgn (f w) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_add, h1, sgn_add, sgn_one]
    ring
  omega

omit [Fintype V] in
theorem sum_sgn_of_notMem (hW : B.orthogonal W = W) {b : V} (hb : b ∉ W) :
    ∑ w : W, sgn (B b w) = 0 := by
  refine sum_sgn_eq_zero (B.domRestrict₂ W b) fun hzero => hb ?_
  rw [← h.ker_domRestrict₂ hW]
  exact hzero

omit h [Fintype V] in
theorem sum_sgn_of_mem (hW : B.orthogonal W = W) {b : V} (hb : b ∈ W) :
    ∑ w : W, sgn (B b w) = Fintype.card W := by
  rw [Finset.sum_congr rfl fun w _ => by rw [isotropic hW hb w.2, sgn_zero]]
  simp

/-- **A refinement that vanishes on a Lagrangian is even**: its sign sum is `|W|`. -/
theorem signSum_eq (hW : B.orthogonal W = W) (hq : ∀ w ∈ W, q w = 0) :
    signSum q = Fintype.card W := by
  have h1 : (Fintype.card W : ℤ) * signSum q = ∑ w : W, ∑ x : V, sgn (q (x + w)) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (w : V)) (fun x => sgn (q (x + w)))
      (fun x => sgn (q x)) (fun x => rfl)).symm
  have h2 : ∑ w : W, ∑ x : V, sgn (q (x + w)) = ∑ x : V, sgn (q x) * ∑ w : W, sgn (B x w) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [h x w, hq w w.2, add_zero, sgn_add]
  have h3 : ∑ x : V, sgn (q x) * ∑ w : W, sgn (B x w) =
      ∑ u : W, sgn (q u) * ∑ w : W, sgn (B (u : V) w) := by
    refine (Fintype.sum_of_injective (Subtype.val : W → V) Subtype.val_injective _ _
      (fun x hx => ?_) (fun u => rfl)).symm
    have hx' : x ∉ W := fun hmem => hx ⟨⟨x, hmem⟩, rfl⟩
    rw [h.sum_sgn_of_notMem hW hx', mul_zero]
  have h4 : ∑ u : W, sgn (q u) * ∑ w : W, sgn (B (u : V) w) =
      (Fintype.card W : ℤ) * Fintype.card W := by
    rw [Finset.sum_congr rfl fun u _ => by
      rw [sum_sgn_of_mem hW u.2, hq u u.2, sgn_zero, one_mul]]
    simp
  have hpos : (Fintype.card W : ℤ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [h2, h3, h4] at h1
  exact mul_left_cancel₀ hpos h1

/-- **Parity of the translates**: the sign sum of the translate by `b` is `(-1)^(q b) |W|`,
so the translate is even exactly when `q b = 0`. -/
theorem signSum_shift (hW : B.orthogonal W = W) (hq : ∀ w ∈ W, q w = 0) (b : V) :
    signSum (Theta.shift B q b) = sgn (q b) * Fintype.card W := by
  unfold signSum
  rw [Finset.sum_congr rfl fun x _ => by rw [h.shift_apply b x, sgn_add], ← Finset.sum_mul,
    Fintype.sum_equiv (Equiv.addRight b) (fun x => sgn (q (x + b))) (fun x => sgn (q x))
      (fun x => rfl)]
  have h1 := h.signSum_eq hW hq
  unfold signSum at h1
  rw [h1, mul_comm]

omit [Fintype V] in
/-- **The other cosets**: in a coset `b + W` with `b ∉ W`, the values `q (b + w)` are
`0` and `1` equally often, so half of the translates are even and half are odd. -/
theorem sum_coset_eq_zero (hW : B.orthogonal W = W) (hq : ∀ w ∈ W, q w = 0) {b : V}
    (hb : b ∉ W) : ∑ w : W, sgn (q (b + w)) = 0 := by
  rw [Finset.sum_congr rfl fun w _ => by rw [h b w, hq w w.2, add_zero, sgn_add],
    ← Finset.mul_sum, h.sum_sgn_of_notMem hW hb, mul_zero]

end count

end Refines

/-! ### Counting -/

omit [AddCommGroup V] [Module 𝔽 V] in
/-- The sign sum counts the zeros: `2 #{q = 0} = |V| + ∑ (-1)^(q x)`. -/
theorem two_mul_card_zeros [Fintype V] (q : V → 𝔽) :
    2 * ((Finset.univ.filter fun x => q x = 0).card : ℤ) = Fintype.card V + signSum q := by
  have h1 : ((Finset.univ.filter fun x => q x = 0).card : ℤ) =
      ∑ x : V, if q x = 0 then (1 : ℤ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have h2 : (Fintype.card V : ℤ) = ∑ _x : V, (1 : ℤ) := by simp
  rw [h1, h2, signSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold sgn
  split_ifs <;> norm_num

end Theta
