import M23.Wewers.AdicPairs

/-!
A competing complete algebra is determined by its restrictions once the
induced comparison is an isomorphism modulo π. Only the first closed
fibre is assumed to match.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.Pairs

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D]

/-- Lift surjectivity by successive approximation. For injectivity, divide
a kernel element by π repeatedly, cancelling π in the target at each step. -/
theorem adic_bijective {B : Type} [CommRing B] [Algebra R B]
    (π : R) (F : D →ₐ[R] B) [IsAdicComplete (Ideal.span {algebraMap R D π}) D]
    [IsHausdorff (Ideal.span {algebraMap R B π}) B]
    (reg : IsLeftRegular (algebraMap R B π))
    (surj : ∀ b : B, ∃ d, algebraMap R B π ∣ b - F d)
    (reflect : ∀ d, algebraMap R B π ∣ F d → algebraMap R D π ∣ d) :
    Function.Bijective F := by
  constructor
  · have div (n : ℕ) (d : D) (hd : F d = 0) : algebraMap R D π ^ n ∣ d := by
      induction n generalizing d with
      | zero => rw [pow_zero]; exact one_dvd d
      | succ n ih =>
        obtain ⟨e,he⟩ := reflect d (hd.symm ▸ dvd_zero _)
        rw [he, map_mul, F.commutes] at hd
        have eq : F e = 0 := reg (hd.trans (mul_zero _).symm)
        rw [pow_succ', he]
        exact mul_dvd_mul_left _ (ih e eq)
    apply (injective_iff_map_eq_zero F).mpr
    intro d hd
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {algebraMap R D π})).mpr
    intro n
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, sub_zero] using div n d hd
  · let I : Ideal R := Ideal.span {π}
    have : IsPrecomplete I D := by
      apply (IsPrecomplete.map_algebraMap_iff (S := D)).mp
      unfold I
      rw [Ideal.map_span, Set.image_singleton]
      infer_instance
    have : IsHausdorff I B := by
      apply (IsHausdorff.map_algebraMap_iff (S := B)).mp
      unfold I
      rw [Ideal.map_span, Set.image_singleton]
      infer_instance
    apply surjective_of_mkQ_comp_surjective (I := I) (f := F.toLinearMap)
    intro z
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨d,hd⟩ := surj b
    refine ⟨d,Eq.symm ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    unfold I
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hd

variable {A C W : Type} [CommRing A] [CommRing C] [CommRing W]
    [Algebra R A] [Algebra R C] [Algebra R W]
    (f : A →ₐ[R] W) (g : C →ₐ[R] W) (u : D →ₐ[R] A) (v : D →ₐ[R] C)
    (huv : ∀ d, f (u d) = g (v d))

/-- The comparison is forced by the given restrictions on both charts. -/
def comparison : D →ₐ[R] Pairs f g :=
  (u.prod v).codRestrict (f.pullback g) huv

/-- An isomorphism modulo π induced by compatible restriction maps
determines the complete algebra uniquely, respecting those same maps. -/
theorem adic_unique (π : R)
    [IsAdicComplete (Ideal.span {algebraMap R D π}) D]
    [IsAdicComplete (Ideal.span {algebraMap R A π}) A]
    [IsAdicComplete (Ideal.span {algebraMap R C π}) C]
    [IsHausdorff (Ideal.span {algebraMap R W π}) W]
    (ha : IsLeftRegular (algebraMap R A π)) (hc : IsLeftRegular (algebraMap R C π))
    (hw : IsLeftRegular (algebraMap R W π))
    (surj : ∀ b : Pairs f g, ∃ d, algebraMap R (Pairs f g) π ∣ b - comparison f g u v huv d)
    (reflect : ∀ d, algebraMap R (Pairs f g) π ∣ comparison f g u v huv d → algebraMap R D π ∣ d) :
    ∃! e : D ≃ₐ[R] Pairs f g,
      (left f g).comp e.toAlgHom = u ∧ (right f g).comp e.toAlgHom = v := by
  have := adic_complete f g π hw
  have bij := adic_bijective π (comparison f g u v huv) (adic_regular f g π ha hc) surj reflect
  refine ⟨AlgEquiv.ofBijective _ bij,⟨rfl,rfl⟩,?_⟩
  intro e he
  exact AlgEquiv.ext fun d => ext f g (AlgHom.congr_fun he.1 d) (AlgHom.congr_fun he.2 d)

end Mathieu.LocalTails.Affine.Pairs
