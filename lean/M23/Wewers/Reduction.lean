import M23.Wewers.Patch

/-!
Reduction of the glued algebra modulo a scalar. Surjectivity of the difference
map on the overlap allows a lift of every compatible pair. Surjectivity on
the torsion killed by the scalar controls the kernel, including for a
nilpotent scalar in an Artinian base.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.Pairs

variable {R A C W A' C' W' : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
  [CommRing A'] [CommRing C'] [CommRing W']
  [Algebra R A] [Algebra R C] [Algebra R W] [Algebra R A'] [Algebra R C'] [Algebra R W']
  (f : A →ₐ[R] W) (g : C →ₐ[R] W) (f' : A' →ₐ[R] W') (g' : C' →ₐ[R] W')
  (a : A →ₐ[R] A') (c : C →ₐ[R] C') (w : W →ₐ[R] W')
  (hf : ∀ x, w (f x) = f' (a x)) (hg : ∀ x, w (g x) = g' (c x))

/-- The map on compatible pairs induced by commuting restriction squares. -/
def reduce : Pairs f g →ₐ[R] Pairs f' g' :=
  ((a.comp (left f g)).prod (c.comp (right f g))).codRestrict (f'.pullback g') fun x => by
    change f' (a (left f g x)) = g' (c (right f g x))
    rw [← hf, ← hg, match_on_overlap]

@[simp] theorem left_reduce (x : Pairs f g) :
    left f' g' (reduce f g f' g' a c w hf hg x) = a (left f g x) := rfl

@[simp] theorem right_reduce (x : Pairs f g) :
    right f' g' (reduce f g f' g' a c w hf hg x) = c (right f g x) := rfl

variable (z : R) (sa : Function.Surjective a) (sc : Function.Surjective c)
  (ka : ∀ x, a x = 0 ↔ algebraMap R A z ∣ x)
  (kc : ∀ x, c x = 0 ↔ algebraMap R C z ∣ x)
  (kw : ∀ x, w x = 0 ↔ algebraMap R W z ∣ x)
  (diff : ∀ x : W, ∃ u v, x = f u - g v)
  (torsion : ∀ x : W, z • x = 0 → ∃ u v, x = f u - g v ∧ z • u = 0 ∧ z • v = 0)

include sa sc ka kc kw diff in
/-- Lift each component and correct the difference by multiples of z. -/
theorem reduce_surjective : Function.Surjective (reduce f g f' g' a c w hf hg) := by
  intro y
  obtain ⟨u,hu⟩ := sa (left f' g' y)
  obtain ⟨v,hv⟩ := sc (right f' g' y)
  have hw : w (f u - g v) = 0 := by
    rw [map_sub, hf, hg, hu, hv, match_on_overlap, sub_self]
  obtain ⟨d, hd⟩ := (kw _).mp hw
  obtain ⟨p,q,hpq⟩ := diff d
  have eq : f (u - algebraMap R A z * p) = g (v - algebraMap R C z * q) := by
    rw [map_sub, map_sub, map_mul, map_mul, f.commutes, g.commutes,
      sub_eq_sub_iff_sub_eq_sub, hd, hpq, mul_sub]
  refine ⟨⟨(u - algebraMap R A z * p, v - algebraMap R C z * q), eq⟩, ext f' g' ?_ ?_⟩
  · change a (u - algebraMap R A z * p) = _
    rw [map_sub, (ka _).mpr (dvd_mul_right _ _), sub_zero, hu]
  · change c (v - algebraMap R C z * q) = _
    rw [map_sub, (kc _).mpr (dvd_mul_right _ _), sub_zero, hv]

include ka kc torsion in
/-- After dividing both components by z, their difference on the overlap
is killed by z. Correct the two quotients by torsion before gluing them. -/
theorem ker_reduce : RingHom.ker (reduce f g f' g' a c w hf hg) =
    Ideal.span {algebraMap R (Pairs f g) z} := by
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have ha : a (left f g x) = 0 := by rw [← left_reduce f g f' g' a c w hf hg, h, map_zero]
    have hc : c (right f g x) = 0 := by rw [← right_reduce f g f' g' a c w hf hg, h, map_zero]
    obtain ⟨u,hu⟩ := (ka _).mp ha
    obtain ⟨v,hv⟩ := (kc _).mp hc
    have hw : z • (f u - g v) = 0 := by
      rw [Algebra.smul_def, mul_sub, ← f.commutes, ← map_mul, ← hu, f.commutes,
        ← g.commutes, ← map_mul, ← hv, match_on_overlap, sub_self]
    obtain ⟨p,q,hpq,hp,hq⟩ := torsion _ hw
    have eq : f (u - p) = g (v - q) := by
      rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub, hpq]
    rw [Algebra.smul_def] at hp hq
    refine ⟨⟨(u - p, v - q), eq⟩, ext f g ?_ ?_⟩
    · rw [map_mul, AlgHom.commutes, hu]
      change _ = algebraMap R A z * (u - p)
      rw [mul_sub, hp, sub_zero]
    · rw [map_mul, AlgHom.commutes, hv]
      change _ = algebraMap R C z * (v - q)
      rw [mul_sub, hq, sub_zero]
  · rintro ⟨y,rfl⟩
    apply ext f' g'
    · rw [left_reduce, map_zero, map_mul, AlgHom.commutes]
      exact (ka _).mpr (dvd_mul_right _ _)
    · rw [right_reduce, map_zero, map_mul, AlgHom.commutes]
      exact (kc _).mpr (dvd_mul_right _ _)

include sa sc ka kc kw diff torsion in
/-- Gluing commutes with reduction modulo z, with the induced map on sections. -/
theorem reduction_equiv :
    ∃ e : (Pairs f g ⧸ Ideal.span {algebraMap R (Pairs f g) z}) ≃ₐ[R] Pairs f' g',
      ∀ x, e (Ideal.Quotient.mk _ x) = reduce f g f' g' a c w hf hg x := by
  have surj := reduce_surjective f g f' g' a c w hf hg z sa sc ka kc kw diff
  have ker := ker_reduce f g f' g' a c w hf hg z ka kc torsion
  refine ⟨(Ideal.quotientEquivAlgOfEq R ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective surj), fun x => ?_⟩
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

end Mathieu.LocalTails.Affine.Pairs
