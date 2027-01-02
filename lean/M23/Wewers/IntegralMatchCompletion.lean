import M23.Wewers.IntegralNodeAxes
import M23.Wewers.IntegralNodeFibre
import M23.Wewers.IntegralMatchComplete

/-! The two-series model for the completed node is the actual adic
completion of the affine special fibre at its origin. Both axes are
retained under the isomorphism. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Marking Polynomial IsLocalRing
variable (k : Type) [Field k]
local notation "A" => Chart (0 : k)

private def aug : k[X] →ₐ[k] k where
  toRingHom := Polynomial.constantCoeff
  commutes' a := by change (C a).coeff 0 = a; simp

private theorem agree (x : A) :
    (central k x).coeff 0 = (outer k x).coeff 0 := by
  have h : (aug k).comp (central k) = (aug k).comp (outer k) := by
    apply ext
    · simp [central,outer,aug]
    · simp [central,outer,aug]
  exact DFunLike.congr_fun h x

private theorem at_origin (x : A) :
    x ∈ nodeIdeal (0 : k) (by simp) ↔ (central k x).coeff 0 = 0 := by
  let a := IsScalarTower.toAlgHom k k (ResidueField k)
  have h : origin (0 : k) (by simp) = a.comp ((aug k).comp (central k)) := by
    apply ext
    · simp [central,aug]
    · simp [central,aug]
  change origin (0 : k) _ x = 0 ↔ _
  rw [h,AlgHom.comp_apply]
  exact map_eq_zero_iff a a.injective

private theorem chart_power (x : A) (n : ℕ) :
    x ∈ nodeIdeal (0 : k) (by simp)^n ↔
      X^n ∣ central k x ∧ X^n ∣ outer k x := by
  have ht {a b : A} (hl : central k a = central k b) (hr : outer k a = outer k b) :
      a = b :=
    ((axes_fibre k _ _).mpr (agree k b)).unique ⟨hl,hr⟩ ⟨rfl,rfl⟩
  refine Node.pair_power (central k).toRingHom (outer k).toRingHom ht
    (fun s => ((axes_fibre k s s).mpr rfl).exists) (u 0) (v 0) X
    (point_u _ _ _ _) (point_v _ _ _ _) (point_u _ _ _ _) (point_v _ _ _ _)
    _ ?_ x n
  intro b
  change _ ↔ X ∣ central k b ∧ X ∣ outer k b
  rw [at_origin,X_dvd_iff,X_dvd_iff,agree,and_self]

private def includeAxes : A →+* Node k where
  toFun a := ⟨(↑(central k a),↑(outer k a)),by
    change PowerSeries.constantCoeff (↑(central k a) : PowerSeries k) =
      PowerSeries.constantCoeff (↑(outer k a) : PowerSeries k)
    rw [Polynomial.constantCoeff_coe,Polynomial.constantCoeff_coe,agree]⟩
  map_zero' := Node.ext (by change (↑(central k 0) : PowerSeries k) = 0; simp)
    (by change (↑(outer k 0) : PowerSeries k) = 0; simp)
  map_one' := Node.ext (by change (↑(central k 1) : PowerSeries k) = 1; simp)
    (by change (↑(outer k 1) : PowerSeries k) = 1; simp)
  map_mul' a b := Node.ext
    (by change (↑(central k (a*b)) : PowerSeries k) = ↑(central k a) * ↑(central k b); simp)
    (by change (↑(outer k (a*b)) : PowerSeries k) = ↑(outer k a) * ↑(outer k b); simp)
  map_add' a b := Node.ext
    (by change (↑(central k (a+b)) : PowerSeries k) = ↑(central k a) + ↑(central k b); simp)
    (by change (↑(outer k (a+b)) : PowerSeries k) = ↑(outer k a) + ↑(outer k b); simp)

private theorem dense (y : Node k) (n : ℕ) :
    ∃ x, y - includeAxes k x ∈ (Node.origin k)^n := by
  have h := Node.residue y
  rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h
  have he : (PowerSeries.trunc n (Node.left y)).coeff 0 =
      (PowerSeries.trunc n (Node.right y)).coeff 0 := by
    rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,h]
  obtain ⟨x,hx,hy⟩ := ((axes_fibre k _ _).mpr he).exists
  refine ⟨x,?_⟩
  rw [Node.origin_power,map_sub,map_sub]
  change PowerSeries.X^n ∣ Node.left y - (↑(central k x) : PowerSeries k) ∧
    PowerSeries.X^n ∣ Node.right y - (↑(outer k x) : PowerSeries k)
  rw [hx,hy]
  constructor <;> apply PowerSeries.X_pow_dvd_iff.mpr <;> intro m hm <;>
    rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,ite_eq_left hm,sub_self]

theorem special_completion :
    ∃ e : Hat (0 : k) (by simp) ≃+* Node k, ∀ x : A,
      Node.left (e (AdicCompletion.of _ _ x)) = ↑(central k x) ∧
      Node.right (e (AdicCompletion.of _ _ x)) = ↑(outer k x) := by
  have := Node.complete (k := k)
  have hc (n : ℕ) : nodeIdeal (0 : k) (by simp)^n =
      ((Node.origin k)^n).comap (includeAxes k) := by
    ext x
    rw [chart_power,Ideal.mem_comap,Node.origin_power]
    change _ ↔ PowerSeries.X^n ∣ (↑(central k x) : PowerSeries k) ∧
      PowerSeries.X^n ∣ (↑(outer k x) : PowerSeries k)
    simp only [X_pow_dvd_iff,PowerSeries.X_pow_dvd_iff,Polynomial.coeff_coe]
  obtain ⟨e,he⟩ := Infinity.completionEquiv _ _ (includeAxes k) hc (dense k)
  refine ⟨e,fun x => ?_⟩
  rw [he]
  exact ⟨rfl,rfl⟩

end Mathieu.LocalTails.IntegralNode
