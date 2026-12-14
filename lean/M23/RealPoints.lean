/-
Real points, parity, and the hypothesis on the Hurwitz algebra.

For a commutative `ℚ`-algebra `L`, a complex point is an algebra map `L → ℂ` and a real
point is an algebra map `L → ℝ`.  When `L` is the algebra of functions of a finite étale
`ℚ`-scheme `H`, these are the sets `H(ℂ)` and `H(ℝ)`.

* `realPtEquiv`: the real points are the complex points fixed by complex conjugation
  ([Janik26, Proposition 3.1]).
* `card_realPt_modEq`, `nonempty_realPt_of_odd`: the number of real points has the parity
  of the number of complex points; an odd number of complex points forces a real point
  ([Janik26, Corollary 3.2]).
* `HurwitzData`: the one input from geometry that this project does not formalize.  It
  records an identification of the complex points of `L` with an inner Nielsen class
  under which complex conjugation acts by `kappa` ([Janik26, Section 2 and Lemma 4.2]).
  Every theorem that uses it takes it as an explicit argument.
* `HurwitzData.card_realPt`: under that identification the number of real points is the
  number of classes fixed by `kappa`.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite
import M23.Nielsen

noncomputable section

namespace Nielsen

open Complex

variable {L : Type*} [CommRing L] [Algebra ℚ L]

/-- Complex conjugation acting on the complex points of `L`. -/
def conjPt (φ : L →ₐ[ℚ] ℂ) : L →ₐ[ℚ] ℂ := ((starRingEnd ℂ).toRatAlgHom).comp φ

@[simp] theorem conjPt_apply (φ : L →ₐ[ℚ] ℂ) (x : L) : conjPt φ x = (starRingEnd ℂ) (φ x) :=
  rfl

@[simp] theorem conjPt_conjPt (φ : L →ₐ[ℚ] ℂ) : conjPt (conjPt φ) = φ := by
  ext x
  simp

/-- The complex point given by a real point. -/
def ofRealPt (ψ : L →ₐ[ℚ] ℝ) : L →ₐ[ℚ] ℂ := (Complex.ofRealHom.toRatAlgHom).comp ψ

@[simp] theorem ofRealPt_apply (ψ : L →ₐ[ℚ] ℝ) (x : L) : ofRealPt ψ x = (ψ x : ℂ) := rfl

theorem conjPt_ofRealPt (ψ : L →ₐ[ℚ] ℝ) : conjPt (ofRealPt ψ) = ofRealPt ψ := by
  ext x
  simp

/-- The real point given by a complex point fixed by conjugation. -/
def realOfFixed (φ : L →ₐ[ℚ] ℂ) (h : conjPt φ = φ) : L →ₐ[ℚ] ℝ :=
  RingHom.toRatAlgHom
    { toFun := fun x => (φ x).re
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp
      map_mul' := fun x y => by
        have hx : (φ x).im = 0 := conj_eq_iff_im.mp (congrArg (fun f : L →ₐ[ℚ] ℂ => f x) h)
        have hy : (φ y).im = 0 := conj_eq_iff_im.mp (congrArg (fun f : L →ₐ[ℚ] ℂ => f y) h)
        simp [hx, hy] }

@[simp] theorem realOfFixed_apply (φ : L →ₐ[ℚ] ℂ) (h : conjPt φ = φ) (x : L) :
    realOfFixed φ h x = (φ x).re := rfl

/-- **[Janik26, Proposition 3.1].**  The real points are the complex points fixed by
complex conjugation. -/
def realPtEquiv : (L →ₐ[ℚ] ℝ) ≃ {φ : L →ₐ[ℚ] ℂ // conjPt φ = φ} where
  toFun ψ := ⟨ofRealPt ψ, conjPt_ofRealPt ψ⟩
  invFun φ := realOfFixed φ.1 φ.2
  left_inv ψ := by
    ext x
    simp
  right_inv φ := by
    apply Subtype.ext
    ext x
    have hx : (starRingEnd ℂ) (φ.1 x) = φ.1 x :=
      congrArg (fun f : L →ₐ[ℚ] ℂ => f x) φ.2
    simpa using conj_eq_iff_re.mp hx

/-- **[Janik26, Corollary 3.2], parity.**  The number of real points and the number of
complex points have the same parity. -/
theorem card_realPt_modEq [Finite (L →ₐ[ℚ] ℂ)] :
    Nat.card (L →ₐ[ℚ] ℝ) ≡ Nat.card (L →ₐ[ℚ] ℂ) [MOD 2] := by
  classical
  have := Fintype.ofFinite (L →ₐ[ℚ] ℂ)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (f := (conjPt : (L →ₐ[ℚ] ℂ) → (L →ₐ[ℚ] ℂ)))
    (p := 2) (n := 1) (by
      ext1 φ
      simp)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  have e : Nat.card (L →ₐ[ℚ] ℝ)
      = Nat.card (Function.fixedPoints (conjPt : (L →ₐ[ℚ] ℂ) → (L →ₐ[ℚ] ℂ))) :=
    Nat.card_congr realPtEquiv
  rw [e]
  exact h.symm

/-- **[Janik26, Corollary 3.2].**  An odd number of complex points forces a real point. -/
theorem nonempty_realPt_of_odd [Finite (L →ₐ[ℚ] ℂ)] (h : Odd (Nat.card (L →ₐ[ℚ] ℂ))) :
    Nonempty (L →ₐ[ℚ] ℝ) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : Nat.card (L →ₐ[ℚ] ℝ) = 0 := Nat.card_of_isEmpty
  have h1 := card_realPt_modEq (L := L)
  rw [h0] at h1
  obtain ⟨n, hn⟩ := h
  rw [hn] at h1
  unfold Nat.ModEq at h1
  omega

/-! ### The hypothesis from geometry -/

variable {G : Type*} [Group G]

/-- **The input from geometry.**

Let `G` be a finite group with trivial centre and `C₁, C₂, C₃` conjugacy classes, attached
to three branch points of which the first is real and the other two are complex
conjugate, as for `(0, √-23, -√-23)` in [Janik26].  When the passport is stable under
the absolute Galois group, the covers of the projective line with this ramification are
the complex points of a finite étale `ℚ`-scheme `H`, the Hurwitz space, and `L` is its
algebra of functions.

The structure records the two facts about `L` that the arguments of [Janik26] use:

* `pts`: the Riemann existence theorem identifies the complex points of `H` with the
  inner Nielsen class;
* `pts_conj`: under this identification complex conjugation acts by
  `(a, b, c) ↦ (a⁻¹, c⁻¹, b⁻¹)` ([Janik26, Lemma 4.2] followed by a braid move, see
  `Nielsen.braidOrbit_mirror`).

Neither is proved here: the fundamental group of the punctured sphere, the Riemann
existence theorem and Hurwitz spaces are not available in Mathlib.  No instance of this
structure is constructed, and the theorems below are conditional on one being given. -/
structure HurwitzData (C₁ C₂ C₃ : ConjClasses G) (L : Type*) [CommRing L] [Algebra ℚ L] where
  /-- The complex points of the Hurwitz space are the classes of triples. -/
  pts : (L →ₐ[ℚ] ℂ) ≃ NiIn C₁ C₂ C₃
  /-- Complex conjugation acts on the classes by `kappa`. -/
  pts_conj : ∀ φ : L →ₐ[ℚ] ℂ, ((pts (conjPt φ) : NiIn C₁ C₂ C₃) : Cls G) = kappaCls (pts φ)

namespace HurwitzData

variable {C₁ C₂ C₃ : ConjClasses G} (D : HurwitzData C₁ C₂ C₃ L)
include D

/-- The number of complex points is the size of the inner Nielsen class. -/
theorem card_complexPt : Nat.card (L →ₐ[ℚ] ℂ) = (NiIn C₁ C₂ C₃).ncard := by
  rw [Nat.card_congr D.pts, Nat.card_coe_set_eq]

/-- **[Janik26, Theorem 1.1], general form.**  If the inner Nielsen class has an odd
number of elements, there is a real point.  The action of complex conjugation on the
classes is not used: only that it is an involution of an odd set. -/
theorem nonempty_realPt_of_odd (h : Odd (NiIn C₁ C₂ C₃).ncard) : Nonempty (L →ₐ[ℚ] ℝ) := by
  have hfin : (NiIn C₁ C₂ C₃).Finite := Set.finite_of_ncard_ne_zero (by
    obtain ⟨n, hn⟩ := h
    omega)
  have : Finite (NiIn C₁ C₂ C₃) := hfin
  have : Finite (L →ₐ[ℚ] ℂ) := Finite.of_equiv _ D.pts.symm
  apply Nielsen.nonempty_realPt_of_odd
  rw [D.card_complexPt]
  exact h

/-- The number of real points is the number of classes fixed by `kappa`. -/
theorem card_realPt :
    Nat.card (L →ₐ[ℚ] ℝ) = {x ∈ NiIn C₁ C₂ C₃ | kappaCls x = x}.ncard := by
  have e1 : {φ : L →ₐ[ℚ] ℂ // conjPt φ = φ} ≃
      {y : NiIn C₁ C₂ C₃ // kappaCls (y : Cls G) = y} :=
    D.pts.subtypeEquiv (fun φ => by
      constructor
      · intro h
        rw [← D.pts_conj, h]
      · intro h
        apply D.pts.injective
        apply Subtype.ext
        rw [D.pts_conj, h])
  have e2 := Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Cls G => x ∈ NiIn C₁ C₂ C₃)
    (fun x : Cls G => kappaCls x = x)
  rw [Nat.card_congr realPtEquiv, Nat.card_congr e1, Nat.card_congr e2,
    ← Nat.card_coe_set_eq]
  rfl

end HurwitzData

end Nielsen

end
