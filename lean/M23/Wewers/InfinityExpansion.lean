import M23.Wewers.InfinitySubstitution

/-!
Power series with the substitution action X ↦ t have basis 1,X,...,X^(d-1)
when ord(t) = d > 0. Peel off d ordinary coefficients at a time and
divide by t. The recursive expansion works also when d is divisible by
the characteristic.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries

variable {k : Type} [Field k] {d : ℕ} {t : PowerSeries k}
  (hd : 0 < d) (ht : t.order = d)

theorem associated_X_pow (ht : t.order = d) : Associated t (X ^ d) := by
  have h : t ≠ 0 := fun e => by
    rw [e,order_zero] at ht
    exact ENat.natCast_ne_top _ ht.symm
  have hu := isUnit_divided_by_X_pow_order h
  have h' := associated_mul_unit_left (X ^ t.order.toNat) _ hu
  rw [X_pow_order_mul_divXPowOrder,ht,ENat.toNat_natCast] at h'
  exact h'

private def initial (c : Fin d → k) : PowerSeries k :=
  ∑ i, C (c i) * X ^ i.val

private theorem initial_coeff (c : Fin d → k) (j : Fin d) :
    coeff j.val (initial c) = c j := by
  simp only [initial,map_sum,coeff_C_mul_X_pow,Fin.val_inj]
  simp

private theorem step_exists (ht : t.order = d) (f : PowerSeries k) :
    ∃ g, f = t * g + initial (fun i : Fin d => coeff i.val f) := by
  have h : t ∣ f - initial (fun i : Fin d => coeff i.val f) := by
    rw [(associated_X_pow ht).dvd_iff_dvd_left,X_pow_dvd_iff]
    intro n hn
    rw [map_sub,initial_coeff _ ⟨n,hn⟩,sub_self]
  exact ⟨h.choose,sub_eq_iff_eq_add.mp h.choose_spec⟩

private def step (ht : t.order = d) (f : PowerSeries k) : PowerSeries k :=
  (step_exists ht f).choose

private def digits (ht : t.order = d) (f : PowerSeries k) (i : Fin d) : PowerSeries k :=
  mk (fun n => coeff i.val ((step ht)^[n] f))

private def tail (c : Fin d → PowerSeries k) (i : Fin d) : PowerSeries k :=
  mk (fun n => coeff (n+1) (c i))

private def assemble (c : Fin d → PowerSeries k) : PowerSeries k :=
  ∑ i, sub hd ht (c i) * X ^ i.val

private theorem assemble_step (c : Fin d → PowerSeries k) :
    assemble hd ht c = t * assemble hd ht (tail c) + initial (fun i => constantCoeff (c i)) := by
  unfold assemble initial
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : c i = X * tail c i + C (constantCoeff (c i)) := eq_X_mul_shift_add_const _
  have hm := congrArg (sub hd ht) hc
  rw [map_add,map_mul,sub_X,sub_C] at hm
  rw [hm,add_mul,mul_assoc]

private theorem assemble_digits (f : PowerSeries k) : assemble hd ht (digits ht f) = f := by
  let err (g : PowerSeries k) := assemble hd ht (digits ht g) - g
  have rel (g : PowerSeries k) : err g = t * err (step ht g) := by
    have ht' : tail (digits ht g) = digits ht (step ht g) := by
      funext i
      ext n
      simp only [tail,digits,coeff_mk,Function.iterate_succ_apply]
    have hc (i : Fin d) : constantCoeff (digits ht g i) = coeff i.val g := by
      rw [← coeff_zero_eq_constantCoeff_apply,digits,coeff_mk]
      rfl
    have hg : g = t * step ht g + initial (fun i : Fin d => coeff i.val g) :=
      (step_exists ht g).choose_spec
    unfold err
    rw [assemble_step,ht']
    simp only [hc]
    rw [mul_sub,sub_eq_sub_iff_add_eq_add]
    conv => rhs; rhs; rw [hg]
    rw [add_assoc,add_comm (initial _)]
  have van (n : ℕ) (g : PowerSeries k) : X ^ n ∣ err g := by
    induction n generalizing g with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      rw [pow_succ',rel g]
      exact mul_dvd_mul (X_dvd_iff.mpr (order_ne_zero_iff_constCoeff_eq_zero.mp
        (by rw [ht]; exact_mod_cast hd.ne'))) (ih _)
  apply sub_eq_zero.mp
  exact (forall_coeff_eq_zero _).mp (fun n => X_pow_dvd_iff.mp (van (n+1) f) n (Nat.lt_succ_self _))

private theorem assemble_inj : Function.Injective (assemble hd ht) := by
  have step_eq {c c' : Fin d → PowerSeries k} (h : assemble hd ht c = assemble hd ht c') :
      (∀ i, constantCoeff (c i) = constantCoeff (c' i)) ∧
      assemble hd ht (tail c) = assemble hd ht (tail c') := by
    rw [assemble_step,assemble_step hd ht c'] at h
    have hc (i : Fin d) : constantCoeff (c i) = constantCoeff (c' i) := by
      have hz (a : PowerSeries k) : coeff i.val (t * a) = 0 :=
        X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (associated_X_pow ht).symm.dvd a) _ i.isLt
      simpa only [map_add,hz,initial_coeff,zero_add] using congrArg (coeff i.val) h
    refine ⟨hc,?_⟩
    simp only [hc,add_left_inj] at h
    exact mul_left_cancel₀ (fun e => by rw [e,order_zero] at ht; exact ENat.natCast_ne_top _ ht.symm) h
  intro c c' h
  funext i
  ext n
  induction n generalizing c c' with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply]
    exact (step_eq h).1 i
  | succ n ih =>
    simpa only [tail,coeff_mk] using ih (step_eq h).2

theorem expansion (y : PowerSeries k) :
    ∃! c : Fin d → PowerSeries k, (∑ i, sub hd ht (c i) * X^i.val) = y :=
  ⟨digits ht y,assemble_digits hd ht y,
    fun _ h => assemble_inj hd ht (h.trans (assemble_digits hd ht y).symm)⟩

end Mathieu.LocalTails.Infinity
