import M23.Wewers.GlobalCompletionBranchQuotient

/-! The quotient parameter t = a^11 is étale at every wild section.
We exhibit both substitutions on the complete formal disks. The
inverse has the prescribed constant term, so the eleven inverse roots
of t have pairwise unit differences in the completed target. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open PowerSeries IsLocalRing
variable {R : Type} [CommRing R]
local notation "S" => PowerSeries R

private theorem inverse_parameter {t : S} (h : constantCoeff t = 0) (l : IsUnit (coeff 1 t)) :
    ∃ e : S ≃+* S, (∀ r, e (C r) = C r) ∧ e X = t ∧ constantCoeff (e.symm X) = 0 := by
  let b := t.substInvOfIsUnit l
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero h
  have hb : HasSubst b := HasSubst.substInvOfIsUnit t l
  let f : S →+* S := (substAlgHom (R := R) ht).toRingHom
  let g : S →+* S := (substAlgHom (R := R) hb).toRingHom
  have fe (x : S) : f x = subst t x := congrFun (coe_substAlgHom ht) x
  have ge (x : S) : g x = subst b x := congrFun (coe_substAlgHom hb) x
  have fg : f.comp g = RingHom.id S := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,fe,ge]
    rw [subst_comp_subst_apply hb ht,t.subst_substInvOfIsUnit_left h l,X_subst]
    rfl
  have gf : g.comp f = RingHom.id S := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,ge,fe]
    rw [subst_comp_subst_apply ht hb,t.subst_substInvOfIsUnit_right h l,X_subst]
    rfl
  refine ⟨RingEquiv.ofRingHom f g fg gf,fun r => (fe _).trans (subst_C r),substAlgHom_X ht,?_⟩
  change constantCoeff (g X) = 0
  rw [show g X = b from substAlgHom_X hb]
  exact constantCoeff_substInvOfIsUnit t l

variable [IsLocalRing R] [CharP (ResidueField R) 23] {η ζ : R}

theorem completed_parameter (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (j : Position) (s : Bool) (i : Fin 11) :
    let w := point η ζ j s i
    let d := scale ζ j s ^ 11
    ∃ e : S ≃+* S, (∀ r, e (C r) = C r) ∧ e X = (X + C w)^11 - C d ∧
      constantCoeff (e.symm (X + C w)) = w ∧
      ∀ p, e (translation d p) = translation w (Polynomial.expand R 11 p) := by
  intro w d
  have hw : IsUnit w := by
    apply IsUnit.mul _ ((hη.isUnit (by decide)).pow _)
    cases s
    · exact isUnit_one
    · exact (hζ.isUnit (by decide)).pow _
  have hw' : w^11 = d := by
    unfold w d point
    rw [mul_pow,← pow_mul,Nat.mul_comm (index i),pow_mul,hη.pow_eq_one,one_pow,mul_one]
  have hu : IsUnit (11 : R) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat,← Nat.cast_ofNat (n:=11),
      Ne,CharP.cast_eq_zero_iff (ResidueField R) 23]
    decide
  let t : S := (X + C w)^11 - C d
  have h : constantCoeff t = 0 := by simp [t,hw']
  have l : IsUnit (coeff 1 t) := by
    simpa [t,coeff_one_pow] using hu.mul (hw.pow 10)
  obtain ⟨e,hc,hx,hb⟩ := inverse_parameter h l
  refine ⟨e,hc,hx,?_,?_⟩
  · rw [map_add,map_add,hb,e.symm_apply_eq.mpr (hc w).symm,constantCoeff_C,zero_add]
  · have he : e.toRingHom.comp (translation d) =
        (translation w).comp (Polynomial.expand R 11).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        change e (translation d (Polynomial.C r)) =
          translation w (Polynomial.expand R 11 (Polynomial.C r))
        rw [Polynomial.expand_C,translation,translation,Polynomial.coe_eval₂RingHom,
          Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_C,hc]
      · change e (translation d Polynomial.X) = translation w (Polynomial.expand R 11 Polynomial.X)
        rw [Polynomial.expand_X,map_pow,translation,translation,Polynomial.coe_eval₂RingHom,
          Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_X,map_add,hx,hc]
        exact sub_add_cancel _ _
    exact DFunLike.congr_fun he

end Mathieu.LocalTails.Central.Branch
