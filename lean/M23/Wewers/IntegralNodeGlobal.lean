import M23.Wewers.IntegralNodeModel

/-! Injectivity of the four projective chart maps, overlap equations
for nonadjacent charts and invertibility of the marked coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode.Triple
variable {A : Type} [CommRing A] {P Q W : Triple A}

theorem represents_refl (P : Triple A) : P.Represents P :=
  ⟨1,1,1,isUnit_one,isUnit_one,isUnit_one,by simp [rescale]⟩

theorem Represents.symm (h : P.Represents Q) : Q.Represents P := by
  obtain ⟨a,b,e,ha,hb,he,rfl⟩ := h
  obtain ⟨x,hx⟩ := ha.exists_left_inv
  obtain ⟨y,hy⟩ := hb.exists_left_inv
  obtain ⟨z,hz⟩ := he.exists_left_inv
  exact ⟨x,y,z,IsUnit.of_mul_eq_one _ hx,IsUnit.of_mul_eq_one _ hy,IsUnit.of_mul_eq_one _ hz,
    by simp only [rescale,← mul_assoc,hx,hy,hz,one_mul]⟩

theorem Represents.trans (h : P.Represents Q) (g : Q.Represents W) : P.Represents W := by
  obtain ⟨a,b,e,ha,hb,he,rfl⟩ := h
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := g
  exact ⟨a*x,b*y,e*z,ha.mul hx,hb.mul hy,he.mul hz,by simp only [rescale,mul_assoc]⟩

def projectiveRelation (A : Type) [CommRing A] : Setoid (Triple A) :=
  ⟨Represents,represents_refl,Represents.symm,Represents.trans⟩

variable {c d x y z t w : A}

theorem middle_injective (h : (middle d x y).Represents (middle d w z)) :
    x=w ∧ y=z := by
  obtain ⟨a,b,e,_,_,_,eq⟩ := h
  simp only [middle,rescale,Triple.mk.injEq,mul_one] at eq
  exact ⟨by rw [eq.2.2.1,← eq.2.2.2.1,one_mul],by rw [eq.2.1,← eq.1,one_mul]⟩

theorem tail_injective (h : (tail c d x).Represents (tail c d w)) :
    x=w := by
  obtain ⟨a,b,e,_,_,_,eq⟩ := h
  simp only [tail,rescale,Triple.mk.injEq,mul_one] at eq
  rw [eq.1,← eq.2.1,one_mul]

theorem join_opposite (hx : x*y=c) :
    (middle d x y).Represents (tail d c t).mirror ↔ x*(d*t)=1 := by
  constructor
  · rintro ⟨a,b,e,_,_,_,eq⟩
    simp only [middle,tail,mirror,rescale,Triple.mk.injEq,mul_one] at eq
    rw [eq.2.2.1,← eq.2.2.2.1]
  · intro ht
    have hm := (join_middle hx (show (d*t)*(d*x)=d by linear_combination d*ht)).mpr ht
    have hy := (join_tail c (show (d*t)*(d*x)=d by linear_combination d*ht) t).mpr
      (by linear_combination ht)
    exact hm.trans (mirror_represents _ _ hy)

theorem join_ends :
    (tail c d x).Represents (tail d c t).mirror ↔ (c*x)*(d*t)=1 := by
  constructor
  · rintro ⟨a,b,e,_,_,_,eq⟩
    simp only [tail,mirror,rescale,Triple.mk.injEq,mul_one] at eq
    rw [eq.2.2.1,← eq.2.2.2.1]
  · intro h
    have hl := (join_tail d (show (c*x)*(c*(d*t))=c by linear_combination c*h) x).mpr
      (by linear_combination h)
    exact hl.symm.trans ((join_opposite (by linear_combination c*h : (c*x)*(c*(d*t))=c)).mpr h)

/-- Homogeneous change of central coordinate. Its square is scalar. -/
def normalize (b : A) (p : A × A) : A × A := (b*(p.1-p.2),p.1-b*p.2)

theorem normalize_eq (b : A) : normalize b (P.m,P.m') = P.beta b := rfl

theorem normalize_scale (b r : A) (p : A × A) :
    normalize b (r*p.1,r*p.2) = (r*(normalize b p).1,r*(normalize b p).2) := by
  simp only [normalize]
  congr 1 <;> ring

theorem normalize_twice (b : A) (p : A × A) :
    normalize b (normalize b p) = (b*(b-1)*p.1,b*(b-1)*p.2) := by
  simp only [normalize]
  congr 1 <;> ring

theorem normalize_projective [IsLocalRing A] {b : A} (hb : IsUnit b) (h1 : IsUnit (b-1))
    (p : A × A) (h : IsUnit p.1 ∨ IsUnit p.2) :
    IsUnit (normalize b p).1 ∨ IsUnit (normalize b p).2 := by
  have ht : IsUnit (normalize b (normalize b p)).1 ∨ IsUnit (normalize b (normalize b p)).2 := by
    rw [normalize_twice]
    exact Or.imp ((hb.mul h1).mul) ((hb.mul h1).mul) h
  generalize normalize b p = q at *
  rcases ht with h|h
  · have h' : IsUnit (q.1-q.2) := isUnit_of_mul_isUnit_right h
    rw [sub_eq_add_neg] at h'
    simpa using IsLocalRing.isUnit_or_isUnit_of_isUnit_add h'
  · change IsUnit (q.1-b*q.2) at h
    rw [sub_eq_add_neg] at h
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).imp_right
      (fun hz => isUnit_of_mul_isUnit_right (by simpa using hz : IsUnit (b*q.2)))

abbrev PrimitivePair (A : Type) [CommRing A] :=
  {p : A × A // IsUnit p.1 ∨ IsUnit p.2}

def lineRelation (A : Type) [CommRing A] : Setoid (PrimitivePair A) where
  r p q := ∃ r, IsUnit r ∧ p.val = (r*q.val.1,r*q.val.2)
  iseqv := by
    refine ⟨fun p => ⟨1,isUnit_one,by simp⟩,?_,?_⟩
    · rintro p q ⟨r,h,hp⟩
      obtain ⟨s,hs⟩ := h.exists_left_inv
      exact ⟨s,IsUnit.of_mul_eq_one _ hs,by simp [hp,← mul_assoc,hs]⟩
    · rintro p q t ⟨r,h,hp⟩ ⟨s,k,hq⟩
      exact ⟨r*s,h.mul k,by simp [hp,hq,mul_assoc]⟩

/-- Local-ring points of the central projective line. -/
abbrev Line (A : Type) [CommRing A] := Quotient (lineRelation A)

/-- Projective points of the closed model over a local test ring. -/
abbrev Solutions (c d : A) := {p : Triple A // p.Projective ∧ p.Equations c d}

def solutionRelation (c d : A) : Setoid (Solutions c d) :=
  Setoid.comap Subtype.val (projectiveRelation A)

abbrev Model (c d : A) := Quotient (solutionRelation c d)

def middleMap (c d : A) : {p : A × A // p.1*p.2=c} ↪ Model c d where
  toFun p := Quotient.mk _ ⟨middle d p.val.1 p.val.2,(middle_chart c _ _ _).1,
    (middle_chart _ _ _ _).2.mpr p.property⟩
  inj' := by
    intro p q h
    have e := middle_injective (d := d) (x := p.val.1) (y := p.val.2)
      (w := q.val.1) (z := q.val.2) (Quotient.exact h)
    exact Subtype.ext (Prod.ext e.1 e.2)

def tailMap (c d : A) : A ↪ Model c d where
  toFun t := Quotient.mk _ ⟨tail c d t,tail_chart _ _ _⟩
  inj' := by
    intro p q h
    exact tail_injective (c := c) (d := d) (Quotient.exact h)

def reflect (c d : A) : Model c d → Model d c :=
  Quotient.map (fun p => ⟨p.val.mirror,(mirror_projective _).mpr p.property.1,
    (mirror_equations _ _ _).mpr p.property.2⟩) (by
      intro p q h
      exact mirror_represents p.val.mirror q.val h)

theorem reflect_twice (p : Model c d) : reflect d c (reflect c d p) = p := by
  induction p using Quotient.inductionOn with
  | _ _ => rfl

def reverse (c d : A) : Model c d ≃ Model d c :=
  ⟨reflect c d,reflect d c,reflect_twice,reflect_twice⟩

theorem atlas (p : Model c d) :
    (∃ q, p = middleMap c d q) ∨ (∃ t, p = tailMap c d t) ∨
    (∃ q, reverse c d p = middleMap d c q) ∨ (∃ t, reverse c d p = tailMap d c t) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    rcases (cover _ _ _ p.property.1).mp p.property.2 with (⟨x,y,e,h⟩|⟨t,h⟩)|(⟨x,y,e,h⟩|⟨t,h⟩)
    · exact Or.inl ⟨⟨(x,y),e⟩,Quotient.sound h⟩
    · exact Or.inr (Or.inl ⟨t,Quotient.sound h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨(x,y),e⟩,Quotient.sound h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,Quotient.sound h⟩))
def projection (c d : A) : Model c d → Line A :=
  Quotient.map (fun p => ⟨(p.val.m,p.val.m'),p.property.1.2.1⟩) (by
    rintro p q ⟨a,r,e,_,hr,_,eq⟩
    exact ⟨r,hr,congrArg (fun p => (p.m,p.m')) eq⟩)

def graphMap (hc : IsUnit c) (hd : IsUnit d) : Line A → Model c d :=
  Quotient.map (fun p => ⟨graph c d p.val.1 p.val.2,graph_projective c d hc hd p.property,
    graph_equations _ _ _ _⟩) (by
      rintro p q ⟨r,hr,hp⟩
      refine ⟨r,r,r,hr,hr,hr,?_⟩
      simp only [hp,graph,rescale]
      congr 1 <;> ring)

def smoothEquiv (hc : IsUnit c) (hd : IsUnit d) : Model c d ≃ Line A where
  toFun := projection c d
  invFun := graphMap hc hd
  left_inv := by
    intro p
    induction p using Quotient.inductionOn with
    | _ p => exact Quotient.sound (((generic _ _ _ hc hd p.property.1).mp p.property.2).symm)
  right_inv := by
    intro p
    induction p using Quotient.inductionOn with
    | _ _ => rfl


variable [IsLocalRing A] {b : A} (hb : IsUnit b) (h1 : IsUnit (b-1))

def markedMap : Line A → Line A :=
  Quotient.map (fun p => ⟨normalize b p.val,normalize_projective hb h1 _ p.property⟩) (by
    rintro p q ⟨r,hr,hp⟩
    exact ⟨r,hr,(congrArg (normalize b) hp).trans (normalize_scale _ _ _)⟩)

theorem involutive : Function.Involutive (markedMap hb h1) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ p => exact Quotient.sound ⟨b*(b-1),hb.mul h1,normalize_twice b p.val⟩

def markedEquiv : Line A ≃ Line A := (involutive hb h1).toPerm

end Mathieu.LocalTails.IntegralNode.Triple
