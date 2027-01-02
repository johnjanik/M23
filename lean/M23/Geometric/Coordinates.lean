import M23.Geometric.Presentation
import M23.Geometric.Symbols

/-!
Integral coordinates separating all six branches above 23 after adjoining π⁴ = -23.
The two residual components are separated without any Hensel factorization oracle.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz
set_option maxHeartbeats 1200000
def g {R : Type*} [CommRing R] (x : R) : R :=
  -x^5 - 4*x^4 + 43*x^3 + 295*x^2 - 445*x - 4452

theorem factor {R : Type*} [CommRing R] (x : R) :
    f x = ((x-5)*(x+8)^2)^2 + 23*g x := by unfold f g; ring

structure Branch {R : Type*} [CommRing R] (π : R) where
  x : R
  y : R
  z : R
  hy : y * π^2 = (x-5)*(x+8)^2
  hz : z * π = (x-5)*(x+8)
  gy : y^2 = g x
  gz : z^2 = (x-5)*y

section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K] in
theorem integral_x (x : K) (h : f x = 0) : IsIntegral ℤ x := by
  refine ⟨f Polynomial.X, ?_, ?_⟩
  · unfold f
    monicity!
  · simpa [f,map_ofNat] using h

theorem lift_branch {π : 𝓞 K} (hp : π^4 = -23) (x : K) (hx : f x = 0) :
    ∃ b : Branch π, (b.x : K) = x := by
  let p : K := π
  have pp : p^4 = -23 := by
    simpa only [map_pow,map_neg,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hp
  have pn : p ≠ 0 := by intro e; rw [e] at pp; norm_num at pp
  let y := (x-5)*(x+8)^2 / p^2
  let z := (x-5)*(x+8) / p
  have hy : y * p^2 = (x-5)*(x+8)^2 := div_mul_cancel₀ _ (pow_ne_zero _ pn)
  have hz : z * p = (x-5)*(x+8) := div_mul_cancel₀ _ pn
  have gy : y^2 = g x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 pn))
    rw [← mul_pow,hy,← pow_mul,show 2*2=4 by decide,pp]
    rw [factor] at hx
    linear_combination hx
  have gz : z^2 = (x-5)*y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 pn)
    rw [← mul_pow,hz,mul_assoc,hy]
    ring
  let a : 𝓞 K := ⟨x,integral_x x hx⟩
  have yi : IsIntegral ℤ y := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [gy]
    have e : g x = algebraMap (𝓞 K) K (g a) := by
      simp only [g,map_sub,map_neg,map_mul,map_add,map_pow,map_ofNat]; rfl
    rw [e]
    exact (g a).property
  let b : 𝓞 K := ⟨y,yi⟩
  have zi : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [gz]
    have e : (x-5)*y = algebraMap (𝓞 K) K ((a-5)*b) := by
      simp only [map_mul,map_sub,map_ofNat]; rfl
    rw [e]
    exact ((a-5)*b).property
  let c : 𝓞 K := ⟨z,zi⟩
  refine ⟨⟨a,b,c,?_,?_,?_,?_⟩,rfl⟩
  all_goals
    apply RingOfIntegers.coe_injective
    simp only [map_pow,map_mul,map_sub,map_ofNat,map_add,map_neg,g]
  · exact hy
  · exact hz
  · exact gy
  · exact gz
end

section
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 23]
variable {π : R} (r : R →+* k) (rp : r π = 0)

omit [IsDomain R] in
private theorem gdiff (x u : R) : (x-u) ∣ (g x - g u) := by
  refine ⟨-(x^4+x^3*u+x^2*u^2+x*u^3+u^4) - 4*(x^3+x^2*u+x*u^2+u^3) +
    43*(x^2+x*u+u^2)+295*(x+u)-445,?_⟩
  unfold g
  ring

include rp
omit [IsDomain R] in
theorem alternatives (b : Branch π) :
    (r b.x = 5 ∧ (r b.y)^2 = 11 ∧ r b.z = 0) ∨
    (r b.x = -8 ∧ (r b.y)^2 = 5 ∧ (r b.z)^2 = -13*r b.y) := by
  have p : (23:k) = 0 := pzero
  have hy := congrArg r b.gy
  have hz := congrArg r b.gz
  have hx := congrArg r b.hz
  simp only [g,map_pow,map_mul,map_sub,map_ofNat,map_neg,map_add,rp,mul_zero] at hx hy hz
  rcases mul_eq_zero.mp hx.symm with h|h
  · have a := sub_eq_zero.mp h
    rw [a] at hy hz
    refine Or.inl ⟨a, ?_, (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ?_⟩
    · linear_combination hy + 19 * p
    · simpa using hz
  · have a := eq_neg_of_add_eq_zero_left h
    rw [a] at hy hz
    refine Or.inr ⟨a, ?_, ?_⟩
    · linear_combination hy + 537 * p
    · linear_combination hz

omit [CharP k 23] rp in
private theorem separate {x u t v q d a : R} (hq : r q = 0)
    (h₁ : (t-v)*q = (x-u)*d)
    (h₂ : x-u ∣ (t-v)*a) (hd : r d ≠ 0) (ha : r a ≠ 0) : x = u := by
  by_contra h
  obtain ⟨c,hc⟩ := h₂
  have e : d*a = c*q := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [← mul_assoc,← h₁,← mul_assoc,← hc]
    ring
  have eq := congrArg r e
  rw [map_mul,map_mul,hq,mul_zero] at eq
  exact mul_ne_zero hd ha eq

omit rp in
theorem nonzero (x : k) (h : x^2 = 11 ∨ x^2 = 5) : x ≠ 0 := by
  intro hx
  subst x
  rcases h with h|h <;> rw [zero_pow (by decide : 2 ≠ 0)] at h
  · exact (show (11:k) ≠ 0 by exact_mod_cast
      (show ((11:ℕ):k) ≠ 0 from fun e => (by decide : ¬23 ∣ 11) ((CharP.cast_eq_zero_iff k 23 11).mp e))) h.symm
  · exact (show (5:k) ≠ 0 by exact_mod_cast
      (show ((5:ℕ):k) ≠ 0 from fun e => (by decide : ¬23 ∣ 5) ((CharP.cast_eq_zero_iff k 23 5).mp e))) h.symm

theorem injective_branch (b c : Branch π) (ey : r b.y = r c.y) (ez : r b.z = r c.z) :
    b.x = c.x := by
  have h2 : (2:k) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):k) ≠ 0 from fun e => (by decide : ¬23 ∣ 2) ((CharP.cast_eq_zero_iff k 23 2).mp e))
  have h13 : (13:k) ≠ 0 := by
    exact_mod_cast (show ((13:ℕ):k) ≠ 0 from fun e => (by decide : ¬23 ∣ 13) ((CharP.cast_eq_zero_iff k 23 13).mp e))
  have hh : r c.y ≠ 0 := nonzero _ ((alternatives r rp c).imp (·.2.1) (·.2.1))
  have zs : (r b.z)^2 = (r b.x-5)*r b.y := by
    simpa only [map_pow,map_mul,map_sub,map_ofNat] using congrArg r b.gz
  have zt : (r c.z)^2 = (r c.x-5)*r c.y := by
    simpa only [map_pow,map_mul,map_sub,map_ofNat] using congrArg r c.gz
  rw [ey,ez,zt] at zs
  have xx := (sub_left_inj.mp (mul_right_cancel₀ hh zs)).symm
  rcases alternatives r rp c with ⟨h,_,_⟩|⟨h,_,hz⟩
  · let d := (b.x+8)^2 + (c.x-5)*(b.x+c.x+16)
    apply separate r (t:=b.y) (v:=c.y) (q:=π^2) (d:=d) (a:=b.y+c.y)
    · rw [map_pow,rp]; simp
    · rw [sub_mul,b.hy,c.hy]; unfold d; ring
    · rw [mul_comm (b.y-c.y), ← sq_sub_sq,b.gy,c.gy]; exact gdiff _ _
    · simp only [d,map_pow,map_mul,map_add,map_sub,map_ofNat,xx,h,sub_self,zero_mul,add_zero]
      rw [show (5:k)+8 = 13 by norm_num]
      exact pow_ne_zero _ h13
    · rw [map_add,ey,← two_mul]; exact mul_ne_zero h2 hh
  · have zz : r c.z ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : 2 ≠ 0)] at hz
      exact mul_ne_zero (neg_ne_zero.mpr h13) hh hz.symm
    apply separate r (t:=b.z) (v:=c.z) (q:=π) (d:=b.x+c.x+3)
      (a:=(b.z+c.z)*(b.z^2+c.z^2)) rp
    · rw [sub_mul,b.hz,c.hz]; ring
    · rw [← mul_assoc,mul_comm (b.z-c.z),← sq_sub_sq,mul_comm (b.z^2-c.z^2),← sq_sub_sq,b.gz,c.gz,mul_pow,mul_pow,b.gy,c.gy]
      obtain ⟨u,hu⟩ := gdiff b.x c.x
      refine ⟨(b.x-5)^2*u+(b.x+c.x-10)*g c.x,?_⟩
      linear_combination (b.x-5)^2*hu
    · simp only [map_add,map_ofNat,xx,h]
      rw [show (-8:k) + -8 + 3 = -13 by ring]
      exact neg_ne_zero.mpr h13
    · simp only [map_mul,map_add,map_pow,ez,← two_mul]
      exact mul_ne_zero (mul_ne_zero h2 zz) (mul_ne_zero h2 (pow_ne_zero _ zz))

end
end M23Audit.Chart
