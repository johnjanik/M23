import M23.Wewers.Tame

/-!
A square factor in the equation is meaningful only if its vanishing
defines a coordinate. Lift a prescribed value of D through a square-zero
thickening, then lift y. This proves the infinitesimal coordinate property
at each point of the critical divisor.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial TailBasis
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private theorem lift_simple (P : R[X]) (I : Ideal S) (hI : I^2 = ⊥)
    (s : S) (x : S ⧸ I) (hx : aeval x P = Ideal.Quotient.mk I s)
    (hu : IsUnit (aeval x (derivative P))) :
    ∃! z : S, Ideal.Quotient.mk I z = x ∧ aeval z P = s := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  let m := Ideal.Quotient.mkₐ R I
  have hmem : (s - aeval a P) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m _ = 0
    rw [map_sub,← aeval_algHom_apply,sub_eq_zero]
    exact hx.symm
  have u : IsUnit (aeval a (derivative P)) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp
    change IsUnit (m _)
    rw [← aeval_algHom_apply]; exact hu
  obtain ⟨v,hv⟩ := u.exists_right_inv
  let b := v*(s - aeval a P)
  have hb : b ∈ I := I.mul_mem_left _ hmem
  have e : aeval a (derivative P)*b = s - aeval a P := by
    rw [show b = _ from rfl,← mul_assoc,hv,one_mul]
  refine ⟨a+b,⟨?_,?_⟩,?_⟩
  · rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero]
  · rw [aeval_add_of_sq_eq_zero _ _ _ (hI.le (Ideal.pow_mem_pow hb 2)),e,add_sub_cancel]
  · rintro z ⟨hz,hz'⟩
    have hm := Ideal.Quotient.eq.mp hz
    have eq := aeval_add_of_sq_eq_zero P a (z-a) (hI.le (Ideal.pow_mem_pow hm 2))
    rw [add_sub_cancel,hz'] at eq
    have t : z-a = b := u.mul_left_cancel (by rw [e,eq,add_sub_cancel_left])
    rw [← t,add_sub_cancel]

variable (i : Tail)

/-- D is an infinitesimal coordinate along D=0, including over
nonreduced coefficient rings. -/
theorem lift_parameter (hp : IsNilpotent (23 : R)) (I : Ideal S) (hI : I^2 = ⊥)
    (F : i.Source R →ₐ[R] S ⧸ I) (hz : F (i.D R) = 0)
    (s : S) (hs : s ∈ I) :
    ∃! L : i.Source R →ₐ[R] S, (Ideal.Quotient.mkₐ R I).comp L = F ∧ L (i.D R) = s := by
  let x := F (i.coeff R X)
  let z := F (i.radical R)
  obtain ⟨_,hd,_,hy⟩ := i.tame_at R hp F.toRingHom hz
  have hx : aeval x (i.critical R) = Ideal.Quotient.mk I s :=
    (coordinates _ _ F _).trans (hz.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hs).symm)
  have hdx : IsUnit (aeval x (derivative (i.critical R))) := by
    unfold x coeff; rw [coordinates]; exact hd
  obtain ⟨a,⟨ha,ha'⟩,ua⟩ := lift_simple _ I hI s x hx hdx
  have ey : aeval z (X ^ i.n : R[X]) = Ideal.Quotient.mk I (aeval a (i.Q R)) := by
    rw [map_pow,aeval_X,← Ideal.Quotient.mkₐ_eq_mk R,← aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk,ha]
    unfold x z coeff radical
    rw [coordinates,← map_pow,power]
  have hdy : IsUnit (aeval z (derivative (X ^ i.n : R[X]))) := by
    rw [derivative_X_pow, map_mul, aeval_C, map_natCast, map_pow, aeval_X]
    rw [map_mul,map_natCast,map_pow] at hy
    exact hy
  obtain ⟨b,⟨hb,hb'⟩,ub⟩ := lift_simple _ I hI _ _ ey hdy
  rw [map_pow,aeval_X] at hb'
  obtain ⟨L,hl,hl'⟩ := chart_point _ _ a b hb'
  refine ⟨L,⟨chart_ext _ _ ?_ ?_,?_⟩,?_⟩
  · rw [AlgHom.comp_apply,hl]; exact ha
  · rw [AlgHom.comp_apply,hl']; exact hb
  · rw [D,coeff,← coordinates,hl]; exact ha'
  · rintro G ⟨hg,hdg⟩
    have ex := ua (G (i.coeff R X)) ⟨AlgHom.congr_fun hg _,by
      unfold coeff; rw [coordinates]; exact hdg⟩
    have ez := ub (G (i.radical R)) ⟨AlgHom.congr_fun hg _,by
      rw [map_pow,aeval_X,← ex]
      unfold coeff radical; rw [coordinates,← map_pow,power]⟩
    exact chart_ext _ _ (ex.trans hl.symm) (ez.trans hl'.symm)

end Mathieu.LocalTails.Tail
