import M23.Wewers.IntegralNodeOverlaps

/-! With the smoothing parameters inverted the projective equations
give the graph over a projective line. On the closed fibre the graph
is replaced by the central line and two disjoint outer lines, attached
at the two origins of the completed charts. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode.Triple
variable {A : Type} [CommRing A]

private theorem proportional_one {x y a b : A} (hx : IsUnit x)
    (h : IsUnit a ∨ IsUnit b) (e : x*b=y*a) :
    ∃ t, IsUnit t ∧ a=t*x ∧ b=t*y := by
  obtain ⟨r,hr⟩ := hx.exists_right_inv
  let t := r*a
  have ha : a = t*x := by unfold t; rw [mul_comm _ x,← mul_assoc,hr,one_mul]
  have hb : b = t*y := by
    apply hx.mul_left_cancel
    rw [e,ha]
    ring
  refine ⟨t,?_,ha,hb⟩
  rw [ha,hb] at h
  exact h.elim isUnit_of_mul_isUnit_left isUnit_of_mul_isUnit_left

private theorem proportional {x y a b : A} (hx : IsUnit x ∨ IsUnit y)
    (h : IsUnit a ∨ IsUnit b) (e : x*b=y*a) :
    ∃ t, IsUnit t ∧ a=t*x ∧ b=t*y := by
  rcases hx with h'|h'
  · exact proportional_one h' h e
  · obtain ⟨t,ht,hb,ha⟩ := proportional_one h' h.symm e.symm
    exact ⟨t,ht,ha,hb⟩

variable (c d : A) (P : Triple A)
def graph (x y : A) : Triple A := ⟨x,c*y,x,y,y,d*x⟩

theorem graph_equations (x y : A) : (graph c d x y).Equations c d := by
  simp only [graph,Equations]
  exact ⟨mul_comm _ _,mul_comm _ _⟩

theorem graph_projective {x y : A} (hc : IsUnit c) (hd : IsUnit d)
    (h : IsUnit x ∨ IsUnit y) : (graph c d x y).Projective := by
  refine ⟨h.imp_right (fun hy => hc.mul hy),h,h.symm.imp_right (fun hx => hd.mul hx)⟩

theorem generic (hc : IsUnit c) (hd : IsUnit d) (h : P.Projective) :
    P.Equations c d ↔ P.Represents (graph c d P.m P.m') := by
  have hg := graph_projective c d hc hd h.2.1
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨a,ha,hl,hl'⟩ := proportional hg.1 h.1 l
    obtain ⟨e,he,hn,hn'⟩ := proportional hg.2.2 h.2.2 r
    refine ⟨a,1,e,ha,isUnit_one,he,?_⟩
    simp only [graph] at hl hl' hn hn'
    simp only [rescale,graph,one_mul,← hl,← hl',← hn,← hn']
  · rintro ⟨a,b,e,ha,hb,he,eq⟩
    exact eq.symm ▸ (rescale_iff _ _ _ _ _ _ ha hb he).mpr (graph_equations _ _ _ _)

theorem closed [IsDomain A] (h : P.Projective) :
    P.Equations 0 0 ↔ (P.l'=0 ∧ P.n'=0) ∨ (P.m=0 ∧ P.n'=0) ∨ (P.m'=0 ∧ P.l'=0) := by
  simp only [Equations,zero_mul,mul_eq_zero]
  have hh : P.m ≠ 0 ∨ P.m' ≠ 0 := h.2.1.imp IsUnit.ne_zero IsUnit.ne_zero
  tauto

theorem closed_origin [IsDomain A] (h : P.Projective) :
    (P.l'=0 ∧ P.m=0 ∧ P.n'=0) ↔ P.Represents (middle 0 0 0) := by
  constructor
  · rintro ⟨hl,hm,hn⟩
    have hu : IsUnit P.l ∧ IsUnit P.m' ∧ IsUnit P.n := by
      simpa [Projective,hl,hm,hn] using h
    refine ⟨P.l,P.m',P.n,hu.1,hu.2.1,hu.2.2,?_⟩
    cases P
    simp only at hl hm hn
    simp only [middle,rescale,hl,hm,hn,mul_zero,mul_one]
  · rintro ⟨a,b,e,_,_,_,rfl⟩
    simp [rescale,middle]

theorem disjoint_ends [IsDomain A] (h : P.Projective) : ¬ (P.m=0 ∧ P.m'=0) := by
  rintro ⟨a,b⟩
  exact h.2.1.elim (fun h => h.ne_zero a) (fun h => h.ne_zero b)

theorem distinct_nodes [IsDomain A] :
    ¬ (middle (0:A) 0 0).Represents (middle 0 0 0).mirror := by
  rw [join_middle (by simp) (by simp)]
  simp

/-- The wild branch sections lie over 1 and b on the central line.
The third section has primitive-tail coordinate 0 and middle coordinate 0. -/
def wild (x : A) : Triple A := graph c d x 1
def tame : Triple A := tail c d 0

theorem wild_point (x : A) (h : IsUnit x) :
    (wild c d x).Projective ∧ (wild c d x).Equations c d :=
  ⟨⟨Or.inl h,Or.inl h,Or.inl isUnit_one⟩,graph_equations _ _ _ _⟩

theorem tame_point : (tame c d).Projective ∧ (tame c d).Equations c d :=
  tail_chart _ _ _

theorem different_middle (Q : Triple A) (hp : P.m' = 1) (hq : Q.m' = 1) (h : P.m ≠ Q.m) :
    ¬ P.Represents Q := by
  rintro ⟨a,b,e,_,_,_,rfl⟩
  change b*Q.m' = 1 at hp
  rw [hq,mul_one] at hp
  exact h (show b*Q.m = Q.m by rw [hp,one_mul])

theorem disjoint_sections [Nontrivial A] {b : A} (hb : IsUnit b) (h1 : IsUnit (b-1)) :
    ¬ (wild c d 1).Represents (wild c d b) ∧
    ¬ (wild c d 1).Represents (tame c d) ∧
    ¬ (wild c d b).Represents (tame c d) :=
  ⟨different_middle _ _ rfl rfl (sub_ne_zero.mp h1.ne_zero).symm,
    different_middle _ _ rfl rfl (by simp [wild,tame,graph,tail]),
    different_middle _ _ rfl rfl (by simpa only [wild,tame,graph,tail,mul_zero] using hb.ne_zero)⟩

/-- The normalized target coordinate β=b(m-m')/(m-bm') in homogeneous
coordinates. All three marked pairs have a unit entry. -/
def beta (b : A) : A × A := (b*(P.m-P.m'),P.m-b*P.m')

theorem normalized_marks {b : A} (hb : IsUnit b) (h1 : IsUnit (b-1)) :
    (wild c d 1).beta b = (0,1-b) ∧ (wild c d b).beta b = (b*(b-1),0) ∧
    (tame c d).beta b = (-b,-b) ∧
    IsUnit (1-b) ∧ IsUnit (b*(b-1)) ∧ IsUnit (-b) := by
  refine ⟨?_,?_,?_,?_,hb.mul h1,hb.neg⟩
  · simp [wild,graph,beta]
  · simp [wild,graph,beta]
  · simp [tame,tail,beta]
  · simpa only [neg_sub] using h1.neg

def change {B : Type} [CommRing B] (φ : A →+* B) : Triple B :=
  ⟨φ P.l,φ P.l',φ P.m,φ P.m',φ P.n,φ P.n'⟩

theorem traces {B : Type} [CommRing B] (φ : A →+* B) (hc : φ c = 0) (hd : φ d = 0) (x : A) :
    (wild c d x).change φ = ⟨φ x,0,φ x,1,1,0⟩ ∧
      (tame c d).change φ = ⟨0,1,0,1,1,0⟩ := by
  simp [wild,tame,graph,tail,change,hc,hd]

end Mathieu.LocalTails.IntegralNode.Triple
