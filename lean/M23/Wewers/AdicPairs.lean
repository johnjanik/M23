import M23.Wewers.Patch

/-!
Adic completeness of the glued algebra for the coefficient parameter π.
This parameter can differ from the one cutting out the open chart.
Regularity on the overlap makes divisibility detectable on the two charts.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine.Pairs

variable {R A C W : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
  [Algebra R A] [Algebra R C] [Algebra R W]
  (f : A →ₐ[R] W) (g : C →ₐ[R] W) (π : R)

/-- Regularity on the pieces implies regularity on the compatible pairs. -/
theorem adic_regular (ha : IsLeftRegular (algebraMap R A π))
    (hc : IsLeftRegular (algebraMap R C π)) :
    IsLeftRegular (algebraMap R (Pairs f g) π) := by
  intro x y h
  apply ext f g
  · apply ha
    simpa only [map_mul, AlgHom.commutes] using congrArg (left f g) h
  · apply hc
    simpa only [map_mul, AlgHom.commutes] using congrArg (right f g) h

/-- Cancelling π^n on the overlap shows that the quotients still agree. -/
theorem adic_reflect (hreg : IsLeftRegular (algebraMap R W π))
    (n : ℕ) (x : Pairs f g)
    (ha : algebraMap R A π ^ n ∣ left f g x)
    (hc : algebraMap R C π ^ n ∣ right f g x) :
    algebraMap R (Pairs f g) π ^ n ∣ x := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨c,hc⟩ := hc
  have eq : f a = g c := by
    apply hreg.pow n
    have m := match_on_overlap f g x
    rwa [ha,hc,map_mul,map_mul,map_pow,map_pow,f.commutes,g.commutes] at m
  refine ⟨⟨(a,c),eq⟩, ext f g ?_ ?_⟩
  · rw [map_mul,map_pow,AlgHom.commutes]; exact ha
  · rw [map_mul,map_pow,AlgHom.commutes]; exact hc

private theorem map_congruence {n : ℕ} {x y : A}
    (h : x ≡ y [SMOD (Ideal.span {algebraMap R A π} ^ n • ⊤ : Ideal A)]) :
    f x ≡ f y [SMOD (Ideal.span {algebraMap R W π} ^ n • ⊤ : Ideal W)] := by
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h ⊢
  simpa only [map_sub, map_pow, AlgHom.commutes] using map_dvd f h

local notation "IA" => Ideal.span {algebraMap R A π}
local notation "IC" => Ideal.span {algebraMap R C π}
local notation "IW" => Ideal.span {algebraMap R W π}
local notation "IP" => Ideal.span {algebraMap R (Pairs f g) π}

/-- Take limits in the two charts. Separatedness suffices on the overlap
to prove that these limits form a compatible pair. -/
theorem adic_complete [IsAdicComplete IA A] [IsAdicComplete IC C] [IsHausdorff IW W]
    (hreg : IsLeftRegular (algebraMap R W π)) : IsAdicComplete IP (Pairs f g) where
  haus' x h := by
    apply ext f g
    · exact (IsHausdorff.eq_iff_smodEq (I := IA)).mpr fun n =>
        map_congruence (left f g) π (h n)
    · exact (IsHausdorff.eq_iff_smodEq (I := IC)).mpr fun n =>
        map_congruence (right f g) π (h n)
  prec' x h := by
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := IA) (fun n => left f g (x n))
      (fun le => map_congruence (left f g) π (h le))
    obtain ⟨c,hc⟩ := IsPrecomplete.prec' (I := IC) (fun n => right f g (x n))
      (fun le => map_congruence (right f g) π (h le))
    have eq : f a = g c := by
      apply (IsHausdorff.eq_iff_smodEq (I := IW)).mpr
      intro n
      have m := map_congruence f π (ha n)
      rw [match_on_overlap] at m
      exact m.symm.trans (map_congruence g π (hc n))
    refine ⟨⟨(a,c),eq⟩, fun n => ?_⟩
    have la := ha n
    have lc := hc n
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at la lc ⊢
    apply adic_reflect f g π hreg
    · rw [map_sub]; exact la
    · rw [map_sub]; exact lc

end Mathieu.LocalTails.Affine.Pairs
