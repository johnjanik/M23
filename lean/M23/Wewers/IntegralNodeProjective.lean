import M23.Wewers.IntegralNodeTarget

/-! The global target in three projective lines. We work with homogeneous
representatives over local test rings, modulo rescaling in the three
factors. The two bihomogeneous equations admit a cover by exactly the
four affine charts used in the construction. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode

structure Triple (A : Type) where
  l : A
  l' : A
  m : A
  m' : A
  n : A
  n' : A

namespace Triple
variable {A : Type} [CommRing A] (c d : A) (P : Triple A)

/-- The middle coordinate is the coordinate on the central component.
On each outer line the zero mark is the point (0:1). -/
def Projective : Prop :=
  (IsUnit P.l ∨ IsUnit P.l') ∧ (IsUnit P.m ∨ IsUnit P.m') ∧ (IsUnit P.n ∨ IsUnit P.n')

def Equations : Prop :=
  P.m * P.l' = c * P.m' * P.l ∧ P.m' * P.n' = d * P.m * P.n

def rescale (a b e : A) : Triple A :=
  ⟨a*P.l,a*P.l',b*P.m,b*P.m',e*P.n,e*P.n'⟩

def Represents (Q : Triple A) : Prop :=
  ∃ a b e, IsUnit a ∧ IsUnit b ∧ IsUnit e ∧ P = Q.rescale a b e

def mirror : Triple A := ⟨P.n,P.n',P.m',P.m,P.l,P.l'⟩

omit [CommRing A] in
theorem mirror_mirror : P.mirror.mirror = P := rfl
theorem mirror_projective : P.mirror.Projective ↔ P.Projective := by
  unfold Projective mirror
  simp only
  tauto
theorem mirror_equations : P.mirror.Equations d c ↔ P.Equations c d := and_comm

theorem mirror_represents (Q : Triple A) (h : P.mirror.Represents Q) :
    P.Represents Q.mirror := by
  obtain ⟨a,b,e,ha,hb,he,eq⟩ := h
  exact ⟨e,b,a,he,hb,ha,congrArg mirror eq⟩

theorem rescale_iff (a b e : A) (ha : IsUnit a) (hb : IsUnit b) (he : IsUnit e) :
    (P.rescale a b e).Equations c d ↔ P.Equations c d := by
  simp only [Equations,rescale]
  constructor
  · rintro ⟨l,r⟩
    constructor
    · apply (ha.mul hb).mul_left_cancel
      linear_combination l
    · apply (hb.mul he).mul_left_cancel
      linear_combination r
  · rintro ⟨l,r⟩
    constructor
    · linear_combination a*b*l
    · linear_combination b*e*r

def middle (x y : A) : Triple A := ⟨1,y,x,1,1,d*x⟩
def tail (t : A) : Triple A := ⟨t,1,c*t,1,1,d*(c*t)⟩

theorem middle_chart (x y : A) :
    (middle d x y).Projective ∧ ((middle d x y).Equations c d ↔ x*y=c) := by
  simp [Projective,Equations,middle]

theorem tail_chart (t : A) : (tail c d t).Projective ∧ (tail c d t).Equations c d := by
  simp [Projective,Equations,tail]

private theorem divide {x : A} (hx : IsUnit x) (y : A) : ∃ z, x*z = y := by
  obtain ⟨b,hb⟩ := hx.exists_right_inv
  exact ⟨b*y,by rw [← mul_assoc,hb,one_mul]⟩

def LeftCharts : Prop :=
  (∃ x y, x*y=c ∧ P.Represents (middle d x y)) ∨
    ∃ t, P.Represents (tail c d t)

theorem left_coverage (hP : P.Projective) (eq : P.Equations c d) (hm : IsUnit P.m') :
    P.LeftCharts c d := by
  obtain ⟨hl,_,hn⟩ := hP
  obtain ⟨l,r⟩ := eq
  have hN : IsUnit P.n := by
    rcases hn with h|h
    · exact h
    · have g := hm.mul h
      rw [r] at g
      exact isUnit_of_mul_isUnit_right g
  obtain ⟨x,hx⟩ := divide hm P.m
  have hn' : P.n' = P.n*(d*x) := by
    apply hm.mul_left_cancel
    rw [r,← hx]
    ring
  rcases hl with h|h
  · obtain ⟨y,hy⟩ := divide h P.l'
    have e : x*y = c := by
      apply (hm.mul h).mul_left_cancel
      rw [← hx,← hy] at l
      linear_combination l
    refine Or.inl ⟨x,y,e,P.l,P.m',P.n,h,hm,hN,?_⟩
    simp only [rescale,middle,mul_one,hx,hy,← hn']
  · obtain ⟨t,ht⟩ := divide h P.l
    have e : x = c*t := by
      apply (hm.mul h).mul_left_cancel
      rw [← hx,← ht] at l
      linear_combination l
    subst x
    refine Or.inr ⟨t,P.l',P.m',P.n,h,hm,hN,?_⟩
    simp only [rescale,tail,mul_one,hx,ht,← hn']

theorem of_left (h : P.LeftCharts c d) : P.Equations c d := by
  rcases h with ⟨x,y,e,a,b,f,ha,hb,hf,rfl⟩ | ⟨t,a,b,f,ha,hb,hf,rfl⟩
  · exact (rescale_iff _ _ _ _ _ _ ha hb hf).mpr ((middle_chart _ _ _ _).2.mpr e)
  · exact (rescale_iff _ _ _ _ _ _ ha hb hf).mpr (tail_chart _ _ _).2

/-- Coverage and the converse on local test rings. No reducedness,
field or invertibility hypothesis on the smoothing parameters is needed. -/
theorem cover (h : P.Projective) :
    P.Equations c d ↔ P.LeftCharts c d ∨ P.mirror.LeftCharts d c := by
  constructor
  · intro e
    rcases h.2.1 with hp|hp
    · exact Or.inr (left_coverage _ _ _ ((mirror_projective P).mpr h)
        ((mirror_equations c d P).mpr e) hp)
    · exact Or.inl (left_coverage _ _ _ h e hp)
  · rintro (l|r)
    · exact of_left _ _ _ l
    · exact (mirror_equations c d P).mp (of_left _ _ _ r)

end Triple
end Mathieu.LocalTails.IntegralNode
