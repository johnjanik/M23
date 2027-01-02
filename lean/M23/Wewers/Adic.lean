import M23.Wewers.AdicDifference
import M23.Wewers.AdicFinite
import M23.Wewers.AdicPairs
import M23.Wewers.Reduction

/-!
Patching along a complete coefficient ring. The upper overlap is allowed
to be a completed punctured ring. Only its closed fibre has to admit a
difference decomposition. The input on the closed fibre is a finite
algebra of pairs, as constructed by the single-divisor theorem.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.Pairs
variable {R A C W : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
  [Algebra R A] [Algebra R C] [Algebra R W]
  (f : A →ₐ[R] W) (g : C →ₐ[R] W) (π : R)

structure AdicPatch : Prop where
  finite : Module.Finite R (Pairs f g)
  complete : IsAdicComplete (Ideal.span {algebraMap R (Pairs f g) π}) (Pairs f g)
  difference : ∀ x : W, ∃ a c, x = f a - g c
  regularOverlap : IsLeftRegular (algebraMap R W π)

private theorem regular_torsion (hreg : IsLeftRegular (algebraMap R W π))
    (n : ℕ) (x : W) (hx : π ^ n • x = 0) :
    ∃ a c, x = f a - g c ∧ π ^ n • a = 0 ∧ π ^ n • c = 0 := by
  rw [Algebra.smul_def, map_pow] at hx
  have : x = 0 := hreg.pow n (hx.trans (mul_zero _).symm)
  exact ⟨0,0,by rw [map_zero, map_zero, sub_zero, this], smul_zero _, smul_zero _⟩

section
variable [IsAdicComplete (Ideal.span {π}) R]
  [IsAdicComplete (Ideal.span {algebraMap R A π}) A]
  [IsAdicComplete (Ideal.span {algebraMap R C π}) C]
  [IsAdicComplete (Ideal.span {algebraMap R W π}) W]

/-- Lift an affine closed-fibre patch. The reduction maps are required
to agree on the overlap, and their kernels must be the actual coefficient
ideals. No finite or complete source is supplied. -/
theorem adic_patch (hreg : IsLeftRegular (algebraMap R W π))
    {A' C' W' : Type} [CommRing A'] [CommRing C'] [CommRing W']
    [Algebra R A'] [Algebra R C'] [Algebra R W']
    (f' : A' →ₐ[R] W') (g' : C' →ₐ[R] W') [Module.Finite R (Pairs f' g')]
    (a : A →ₐ[R] A') (c : C →ₐ[R] C') (w : W →ₐ[R] W')
    (hf : ∀ x, w (f x) = f' (a x)) (hg : ∀ x, w (g x) = g' (c x))
    (sa : Function.Surjective a) (sc : Function.Surjective c)
    (ka : ∀ x, a x = 0 ↔ algebraMap R A π ∣ x)
    (kc : ∀ x, c x = 0 ↔ algebraMap R C π ∣ x)
    (kw : ∀ x, w x = 0 ↔ algebraMap R W π ∣ x)
    (diff : ∀ x : W', ∃ u v, x = f' u - g' v) : AdicPatch f g π := by
  have mod (x : W) : ∃ u v, algebraMap R W π ∣ x - (f u - g v) := by
    obtain ⟨u,v,h⟩ := diff (w x)
    obtain ⟨u,rfl⟩ := sa u
    obtain ⟨v,rfl⟩ := sc v
    refine ⟨u,v,(kw _).mp ?_⟩
    rw [map_sub, map_sub, hf, hg, h, sub_self]
  have dec := adic_difference f g π mod
  have comp := adic_complete f g π hreg
  have surj := reduce_surjective f g f' g' a c w hf hg π sa sc ka kc kw dec
  have tors := regular_torsion f g π hreg 1
  rw [pow_one] at tors
  have ker := ker_reduce f g f' g' a c w hf hg π ka kc tors
  exact ⟨finite_of_reduction π _ surj ker, comp, dec, hreg⟩

end

/-- Every compatible system of chart reductions recovers the corresponding
coefficient level via the two projection maps. -/
theorem AdicPatch.level (h : AdicPatch f g π) (n : ℕ)
    {A' C' W' : Type} [CommRing A'] [CommRing C'] [CommRing W']
    [Algebra R A'] [Algebra R C'] [Algebra R W']
    (f' : A' →ₐ[R] W') (g' : C' →ₐ[R] W')
    (a : A →ₐ[R] A') (c : C →ₐ[R] C') (w : W →ₐ[R] W')
    (hf : ∀ x, w (f x) = f' (a x)) (hg : ∀ x, w (g x) = g' (c x))
    (sa : Function.Surjective a) (sc : Function.Surjective c)
    (ka : ∀ x, a x = 0 ↔ algebraMap R A (π ^ n) ∣ x)
    (kc : ∀ x, c x = 0 ↔ algebraMap R C (π ^ n) ∣ x)
    (kw : ∀ x, w x = 0 ↔ algebraMap R W (π ^ n) ∣ x) :
    ∃ e : (Pairs f g ⧸ Ideal.span {algebraMap R (Pairs f g) (π ^ n)}) ≃ₐ[R] Pairs f' g',
      ∀ x, e (Ideal.Quotient.mk _ x) = reduce f g f' g' a c w hf hg x :=
  reduction_equiv f g f' g' a c w hf hg (π ^ n) sa sc ka kc kw h.difference
    (regular_torsion f g π h.regularOverlap n)

section
variable {X Y : Type} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y]

abbrev Fibre (R : Type) [CommRing R] (X : Type) [CommRing X] [Algebra R X] (z : R) :=
  X ⧸ Ideal.span {algebraMap R X z}

abbrev residueMap (X : Type) [CommRing X] [Algebra R X] (z : R) : X →ₐ[R] Fibre R X z :=
  Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R X z})

private theorem residue_zero (z : R) (x : X) :
    residueMap X z x = 0 ↔ algebraMap R X z ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- Restriction induced on the actual principal quotients. -/
def fibreMap (z : R) (u : X →ₐ[R] Y) : Fibre R X z →ₐ[R] Fibre R Y z :=
  Ideal.Quotient.liftₐ _ ((residueMap Y z).comp u) fun x hx => by
    apply (residue_zero z _).mpr
    rw [Ideal.mem_span_singleton] at hx
    rw [← u.commutes z]
    exact map_dvd u hx
end

/-- No extra reduction data are needed for the canonical quotients. -/
theorem AdicPatch.quotient (h : AdicPatch f g π) (n : ℕ) :
    ∃ e : Fibre R (Pairs f g) (π ^ n) ≃ₐ[R] Pairs (fibreMap (π ^ n) f) (fibreMap (π ^ n) g),
      ∀ x : Pairs f g,
      (e (residueMap _ (π ^ n) x)).val =
        (residueMap A (π ^ n) (left f g x), residueMap C (π ^ n) (right f g x)) := by
  obtain ⟨e,he⟩ := h.level f g π n (fibreMap _ f) (fibreMap _ g)
    (residueMap A _) (residueMap C _) (residueMap W _) (fun _ => rfl) (fun _ => rfl)
    (Ideal.Quotient.mkₐ_surjective _ _) (Ideal.Quotient.mkₐ_surjective _ _)
    (residue_zero _) (residue_zero _) (residue_zero _)
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

end Mathieu.LocalTails.Affine.Pairs
