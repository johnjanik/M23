import M23.Geometric.Presentation

/-!
The HJLPPZ and Le Lay sextic coordinates are related by Y = 2 + x − x².
This file identifies both root sets equivariantly in characteristic zero.
The polynomial identities are valid integrally and also in characteristic 23.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Hurwitz.Trace
variable {R : Type*} [CommRing R]

def g (y : R) := y^6 - 6*y^5 + 14*y^4 - 2*y^3 - 27*y^2 + 44*y - 44

def coord (x : R) := 2 + x - x^2

def den (y : R) := 2*y^2 - 8

def num (y : R) := y^3 - 4*y^2 - y + 6

theorem norm_identity (y : R) :
    g y = den y ^ 2 * (y - 2) - den y * num y + num y ^ 2 := by
  unfold g den num
  ring

theorem remainder (x y : R) :
    f x = (x^4 - (y+1)*x^2 - (y+4)*x + y^2 - 2*y - 5) * (y - coord x)
      + den y * x - num y := by
  unfold f coord den num
  ring

theorem maps {x : R} (hx : f x = 0) : g (coord x) = 0 := by
  have h : g (coord x) =
      (x^6 - 5*x^5 + 7*x^4 + 5*x^3 - 21*x^2 + 13*x + 4) * f x := by
    unfold f g coord
    ring
  rw [h,hx,mul_zero]

theorem den_ne {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    {y : K} (hy : g y = 0) : den y ≠ 0 := by
  have h : den y * (-15*y^5 + 56*y^4 - 66*y^3 - 222*y^2 + 209*y - 630)
      + g y * (30*y+68) = 2^11 := by
    unfold g den
    ring
  intro ha
  rw [ha,hy,zero_mul,zero_mul,zero_add] at h
  exact pow_ne_zero 11 h₂ h.symm

/-- Exact transport of the six roots with no ordering conventions. -/
def rootEquiv {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) :
    {x : K // f x = 0} ≃ {y : K // g y = 0} where
  toFun x := ⟨coord x.val, maps x.property⟩
  invFun y := ⟨num y.val / den y.val, by
    have ha := den_ne h₂ y.property
    have h : y.val = coord (num y.val / den y.val) := by
      unfold coord
      field_simp
      linear_combination y.property - norm_identity y.val
    rw [remainder _ y.val, ← h, sub_self, mul_zero, zero_add,
      mul_div_cancel₀ _ ha, sub_self]⟩
  left_inv x := by
    apply Subtype.ext
    change num (coord x.val) / den (coord x.val) = x.val
    have h := remainder x.val (coord x.val)
    rw [x.property, sub_self, mul_zero, zero_add] at h
    rw [div_eq_iff (den_ne h₂ (maps x.property)), mul_comm]
    exact (sub_eq_zero.mp h.symm).symm
  right_inv y := by
    apply Subtype.ext
    change coord (num y.val / den y.val) = y.val
    have ha := den_ne h₂ y.property
    unfold coord
    field_simp
    linear_combination norm_identity y.val - y.property

theorem equivariant {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (x : K) : coord (σ x) = σ (coord x) := by
  simp only [coord,map_sub,map_add,map_pow,map_ofNat]

theorem quadratic_shift (x : R) : coord x - 5 = -23 - (x - 5) * (x + 4) := by
  unfold coord
  ring

theorem quartic_shift (x : R) : coord x + 1 = -69 + (x + 8) * (9 - x) := by
  unfold coord
  ring

end M23Audit.Hurwitz.Trace
