import M23.Wewers.IntegralNodeProjective

/-! Transition equations of the projective atlas. These are the
inversions of the middle and outer parameters in IntegralNodeGlue. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode.Triple
variable {A : Type} [CommRing A] {c d x y w z : A}

theorem join_middle (hx : x*y=c) (hw : w*z=d) :
    (middle d x y).Represents (middle c w z).mirror ↔ x*w=1 := by
  constructor
  · rintro ⟨a,b,e,_,_,_,eq⟩
    have h := congrArg Triple.m eq
    have h' := congrArg Triple.m' eq
    change x = b*1 at h
    change 1 = b*w at h'
    rw [h,mul_one,← h']
  · intro h
    have hy : y = c*w := by rw [← hx,mul_comm x,mul_assoc,h,mul_one]
    have hz : d*x = z := by rw [← hw,mul_comm w,mul_assoc,mul_comm w,h,mul_one]
    exact ⟨1,x,1,isUnit_one,IsUnit.of_mul_eq_one _ h,isUnit_one,
      by simp only [rescale,mirror,middle,hy,hz,mul_one,one_mul,h]⟩

theorem join_tail (d : A) (hx : x*y=c) (t : A) :
    (middle d x y).Represents (tail c d t) ↔ y*t=1 := by
  constructor
  · rintro ⟨a,b,e,_,_,_,eq⟩
    have h := congrArg Triple.l' eq
    have h' := congrArg Triple.l eq
    change y = a*1 at h
    change 1 = a*t at h'
    rw [h,mul_one,← h']
  · intro h
    have hy : c*t = x := by rw [← hx,mul_assoc,h,mul_one]
    exact ⟨y,1,1,IsUnit.of_mul_eq_one _ h,isUnit_one,isUnit_one,
      by simp only [rescale,middle,tail,hy,mul_one,one_mul,h]⟩

end Mathieu.LocalTails.IntegralNode.Triple
