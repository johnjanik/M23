import M23.Wewers.IntegralNodeGlobal
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Valuative criterion on the projective target presentation.
For arbitrary smoothing parameters over any valuation ring, a point of
the fraction field has exactly one extension modulo the three projective
scalings. This includes the reducible special fibre. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode.Triple

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

def push (P : Triple A) : Triple B := ⟨f P.l,f P.l',f P.m,f P.m',f P.n,f P.n'⟩

theorem push_projective {P : Triple A} (h : P.Projective) : (push f P).Projective :=
  ⟨h.1.imp (fun e => e.map f) (fun e => e.map f),
   h.2.1.imp (fun e => e.map f) (fun e => e.map f),
   h.2.2.imp (fun e => e.map f) (fun e => e.map f)⟩

theorem push_equations {P : Triple A} {c d : A} (h : P.Equations c d) :
    (push f P).Equations (f c) (f d) := by
  simpa only [Equations,push,map_mul] using And.intro (congrArg f h.1) (congrArg f h.2)

theorem push_represents {P Q : Triple A} (h : P.Represents Q) :
    (push f P).Represents (push f Q) := by
  obtain ⟨a,b,e,ha,hb,he,rfl⟩ := h
  exact ⟨f a,f b,f e,ha.map f,hb.map f,he.map f,by simp only [push,rescale,map_mul]⟩

def mapModel (c d : A) : Model c d → Model (f c) (f d) :=
  Quotient.map (fun P => ⟨push f P.val,push_projective f P.property.1,
    push_equations f P.property.2⟩) (fun _ _ h => push_represents f h)

private theorem descend_scalar {x y a b : A} (hf : Function.Injective f)
    (h : IsUnit x ∨ IsUnit y) (g : IsUnit a ∨ IsUnit b) {r : B}
    (hx : f x = r*f a) (hy : f y = r*f b) :
    ∃ u, IsUnit u ∧ x = u*a ∧ y = u*b := by
  have hr : ∃ u, f u = r := by
    rcases g with ha|hb
    · obtain ⟨z,hz⟩ := ha.exists_right_inv
      exact ⟨x*z,by rw [map_mul,hx,mul_assoc,← map_mul,hz,map_one,mul_one]⟩
    · obtain ⟨z,hz⟩ := hb.exists_right_inv
      exact ⟨y*z,by rw [map_mul,hy,mul_assoc,← map_mul,hz,map_one,mul_one]⟩
  obtain ⟨u,rfl⟩ := hr
  have ex := hf (hx.trans (map_mul f _ _).symm)
  have ey := hf (hy.trans (map_mul f _ _).symm)
  refine ⟨u,?_,ex,ey⟩
  rw [ex,ey] at h
  exact h.elim isUnit_of_mul_isUnit_left isUnit_of_mul_isUnit_left

theorem mapModel_injective (hf : Function.Injective f) (c d : A) :
    Function.Injective (mapModel f c d) := by
  intro P Q
  induction P using Quotient.inductionOn with
  | _ P =>
    induction Q using Quotient.inductionOn with
    | _ Q =>
      intro h
      obtain ⟨a,b,e,_,_,_,he⟩ : (push f P.val).Represents (push f Q.val) := Quotient.exact h
      simp only [push,rescale,Triple.mk.injEq] at he
      obtain ⟨x,hx,h1,h2⟩ := descend_scalar f hf P.property.1.1 Q.property.1.1 he.1 he.2.1
      obtain ⟨y,hy,h3,h4⟩ := descend_scalar f hf P.property.1.2.1 Q.property.1.2.1
        he.2.2.1 he.2.2.2.1
      obtain ⟨z,hz,h5,h6⟩ := descend_scalar f hf P.property.1.2.2 Q.property.1.2.2
        he.2.2.2.2.1 he.2.2.2.2.2
      apply Quotient.sound
      refine ⟨x,y,z,hx,hy,hz,?_⟩
      rw [← show Triple.mk P.val.l P.val.l' P.val.m P.val.m' P.val.n P.val.n' = P.val from rfl,
        h1,h2,h3,h4,h5,h6]
      rfl

variable (V : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
local notation "j" => algebraMap V K

theorem primitive_extension {x y : K} (h : IsUnit x ∨ IsUnit y) :
    ∃ a b : V, ∃ r : K, (IsUnit a ∨ IsUnit b) ∧ IsUnit r ∧ x = r * j a ∧ y = r * j b := by
  by_cases hx : x = 0
  · have hy := h.resolve_left (hx ▸ not_isUnit_zero)
    exact ⟨0,1,y,Or.inr isUnit_one,hy,by rw [hx,map_zero,mul_zero],by rw [map_one,mul_one]⟩
  by_cases hy : y = 0
  · exact ⟨1,0,x,Or.inl isUnit_one,isUnit_iff_ne_zero.mpr hx,by rw [map_one,mul_one],
      by rw [hy,map_zero,mul_zero]⟩
  rcases ValuationRing.isInteger_or_isInteger V (y/x) with ⟨z,hz⟩|⟨z,hz⟩
  · exact ⟨1,z,x,Or.inl isUnit_one,isUnit_iff_ne_zero.mpr hx,by rw [map_one,mul_one],
      by rw [hz,mul_div_cancel₀ _ hx]⟩
  · exact ⟨z,1,y,Or.inr isUnit_one,isUnit_iff_ne_zero.mpr hy,by rw [hz,inv_div,mul_div_cancel₀ _ hy],
      by rw [map_one,mul_one]⟩

theorem valuative (c d : V) : Function.Bijective (mapModel (j) c d) := by
  have inj := IsFractionRing.injective V K
  refine ⟨mapModel_injective _ inj c d,fun p => ?_⟩
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨l,l',a,hl,ha,e1,e2⟩ := primitive_extension V K p.property.1.1
    obtain ⟨m,m',b,hm,hb,e3,e4⟩ := primitive_extension V K p.property.1.2.1
    obtain ⟨n,n',e,hn,he,e5,e6⟩ := primitive_extension V K p.property.1.2.2
    let Q : Triple V := ⟨l,l',m,m',n,n'⟩
    have eq : p.val = (push (j) Q).rescale a b e := by
      rw [← show Triple.mk p.val.l p.val.l' p.val.m p.val.m' p.val.n p.val.n' = p.val from rfl,
        e1,e2,e3,e4,e5,e6]
      rfl
    have hq : Q.Equations c d := by
      have h := p.property.2
      rw [eq,rescale_iff _ _ _ _ _ _ ha hb he] at h
      unfold Equations
      constructor
      · apply inj
        simp only [map_mul]
        exact h.1
      · apply inj
        simp only [map_mul]
        exact h.2
    exact ⟨Quotient.mk _ ⟨Q,⟨hl,hm,hn⟩,hq⟩,Quotient.sound
      (Represents.symm (show p.val.Represents (push (j) Q) from ⟨a,b,e,ha,hb,he,eq⟩))⟩

theorem valuative_unique (c d : V) (p : Model (j c) (j d)) :
    ∃! q : Model c d, mapModel (j) c d q = p := by
  obtain ⟨hi,hs⟩ := valuative V K c d
  obtain ⟨q,hq⟩ := hs p
  exact ⟨q,hq,fun _ h => hi (h.trans hq.symm)⟩

end Mathieu.LocalTails.IntegralNode.Triple
