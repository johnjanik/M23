import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse

/-! For a unit V over any coefficient ring, change the target
parameter t to tV(t). The map taking this new parameter to q^23
has an explicit free basis 1,q,...,q^22. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open PowerSeries
variable {R : Type} [CommRing R]
local notation "S" => PowerSeries R

private def lift23 : S →+* S := (substAlgHom (R := R) (HasSubst.X_pow (by decide : 23 ≠ 0))).toRingHom

private theorem lift23_apply (x : S) : lift23 x = subst (X ^ 23 : S) x :=
  congrFun (coe_substAlgHom (R := R) (HasSubst.X_pow (by decide : 23 ≠ 0))) x

private theorem sum_coeff (c : Fin 23 → S) (k : Fin 23) (n : ℕ) :
    coeff (23*n+k.val) (∑ i : Fin 23, lift23 (c i) * X^i.val) = coeff n (c k) := by
  rw [map_sum,Finset.sum_eq_single k]
  · rw [coeff_mul_X_pow' _ _ _,ite_eq_left (by omega),Nat.add_sub_cancel]
    rw [lift23_apply]
    rw [coeff_subst_X_pow (by decide : 23 ≠ 0),ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left n (by decide : 0 < 23)]
    rfl
  · intro i _ hi
    rw [coeff_mul_X_pow' _ _ _]
    split
    · have ne : ¬ 23 ∣ 23*n+k.val-i.val := by omega
      rw [lift23_apply]
      rw [coeff_subst_X_pow (by decide : 23 ≠ 0),ite_eq_right ne]
    · rfl
  · exact fun e => (e (Finset.mem_univ _)).elim

private theorem expand (y : S) :
    ∃! c : Fin 23 → S, ∑ i : Fin 23, lift23 (c i) * X^i.val = y := by
  let c (i : Fin 23) : S := mk (fun n => coeff (23*n+i.val) y)
  refine ⟨c,?_,?_⟩
  · ext m
    let i : Fin 23 := ⟨m%23,Nat.mod_lt _ (by decide)⟩
    have hm : 23*(m/23)+i.val = m := Nat.div_add_mod m 23
    rw [← hm,sum_coeff]; simp only [c,coeff_mk]
  · intro d hd
    funext i
    ext n
    rw [← sum_coeff d i n,hd]; simp only [c,coeff_mk]

private theorem lift23_inj : Function.Injective (lift23 (R := R)) := by
  intro x y h
  ext n
  have e := congrArg (coeff (23*n)) h
  rw [lift23_apply,lift23_apply] at e
  simp only [coeff_subst_X_pow (by decide : 23 ≠ 0),ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left n (by decide : 0 < 23)] at e
  exact e

theorem change_parameter {V : S} (hV : IsUnit V) :
    ∃ f : S →+* S, Function.Injective f ∧ (∀ r : R, f (C r) = C r) ∧
      f (X*V) = X^23 ∧ (∀ y, ∃! c : Fin 23 → S, ∑ i, f (c i) * X^i.val = y) := by
  let t := X * V
  have h : constantCoeff t = 0 := by simp [t]
  have l : IsUnit (coeff 1 t) := by
    simpa [t,coeff_one_mul] using hV.map constantCoeff
  let b := t.substInvOfIsUnit l
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero h
  have hb : HasSubst b := HasSubst.substInvOfIsUnit t l
  let g : S →+* S := (substAlgHom (R := R) hb).toRingHom
  have ge (x : S) : g x = PowerSeries.subst b x := congrFun (coe_substAlgHom hb) x
  have gi : Function.Injective g := by
    apply Function.LeftInverse.injective (g := fun y : S => y.subst t)
    intro x
    change subst t (g x) = x
    rw [ge]
    rw [subst_comp_subst_apply hb ht,t.subst_substInvOfIsUnit_left h l,X_subst]
  have gs (y : S) : g (y.subst t) = y := by
    rw [ge]
    rw [subst_comp_subst_apply ht hb,t.subst_substInvOfIsUnit_right h l,X_subst]
  refine ⟨lift23.comp g,lift23_inj.comp gi,?_,?_,?_⟩
  · intro r
    rw [RingHom.comp_apply,ge,lift23_apply,subst_C]; exact subst_C r
  · have eq : g t = X := (ge t).trans (t.subst_substInvOfIsUnit_right h l)
    rw [RingHom.comp_apply,eq]
    exact substAlgHom_X (HasSubst.X_pow (by decide : 23 ≠ 0))
  · intro y
    obtain ⟨c,hc,hu⟩ := expand y
    refine ⟨fun i => (c i).subst t,?_,?_⟩
    · simpa only [RingHom.comp_apply,gs] using hc
    · intro d hd
      have eq := hu (fun i => g (d i)) hd
      funext i
      exact gi ((congrFun eq i).trans (gs _).symm)

end Mathieu.LocalTails.Central.Branch
