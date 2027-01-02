import M23.Wewers.InfinityAction
import M23.Wewers.InfinityGroup
import M23.Wewers.InfinityConductor

/-! The full decomposition group, computed by realizing every pair
(sheet, tangent scalar). Test lower ramification on every integral
element of the splitting field, using the uniformizer constructed there. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

omit [CharP k 23] in
theorem id_tangent : Tangent p.v (1 : G) 1 := by
  intro x m a h
  exact ⟨a,h,by simp⟩

theorem inertia_card [IsAlgClosed k] : Nat.card p.D = 253 := by
  classical
  let S := Polynomial.nthRootsFinset 11 (1 : k)
  have : NeZero (11 : k) := ⟨by
    rw [← Nat.cast_ofNat (n := 11),Ne,CharP.cast_eq_zero_iff k 23]
    decide⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 11
  have card : Nat.card ↥S = 11 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact hz.card_nthRootsFinset
  have cases' (x : Fin 23 × ↥S) :
      ∃ g : p.D, p.act g.val 0 = x.1 ∧ Tangent p.v g.val x.2.val := by
    obtain ⟨g,hg,hj,ht,_⟩ := p.realize x.1 x.2
      ((Polynomial.mem_nthRootsFinset (by decide : 0 < 11) 1).mp x.2.property)
    exact ⟨⟨g,hg⟩,hj,ht⟩
  choose f hf using cases'
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      have h := hf x
      rw [e] at h
      exact Prod.ext (h.1.symm.trans (hf y).1) (Subtype.ext
        (h.2.unique (hf y).2 p.uniform))
    · intro g
      obtain ⟨a,ha,ht⟩ := p.scalar g.property
      let x : Fin 23 × ↥S := ⟨p.act g.val 0,a,
        (Polynomial.mem_nthRootsFinset (by decide : 0 < 11) 1).mpr ha⟩
      exact ⟨x,Subtype.ext (p.pair_unique (hf x).2 ht (hf x).1)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,card,Nat.card_fin]

theorem tangent_wild {g : G} (hg : g ∈ p.D) (h : g^23 = 1) :
    Tangent p.v g 1 := by
  obtain ⟨a,_,ha⟩ := p.scalar hg
  have e := ha.pow 23
  rw [h] at e
  have eq : a = 1 := frobenius_inj k 23
    ((e.unique p.id_tangent p.uniform).trans (one_pow 23).symm)
  rwa [eq] at ha

theorem first_tangent {g : G} (h : Infinity.lower p.v 1 g) : Tangent p.v g 1 := by
  obtain ⟨a,_,ht⟩ := p.scalar (lower_decomposition h)
  obtain ⟨x,f,hx,hf⟩ := p.uniform
  obtain ⟨b,hb,hb'⟩ := h _ _ hx
  obtain ⟨c,hc,he⟩ := ht x 1 f (by rw [pow_one];exact hx)
  rw [pow_one] at hc he
  rw [inc_inj k (hb.symm.trans hc),← mul_sub,pow_succ',mul_dvd_mul_iff_left X_ne_zero,
    pow_one,X_dvd_iff,map_sub,he,sub_eq_zero] at hb'
  have eq : a = 1 := mul_right_cancel₀ hf (hb'.trans (one_mul _).symm)
  rwa [eq] at ht

theorem wild_depth {g : G} (h : Tangent p.v g 1) :
    Infinity.lower p.v i.conductor g ∧
    (g ≠ 1 → ¬ Infinity.lower p.v (i.conductor+1) g) := by
  obtain ⟨u,_,hu,ht,lo,hi⟩ := p.realize (p.act g 0) 1 (one_pow 11)
  have eq := p.pair_unique ht h hu
  subst u
  refine ⟨lo rfl,fun hn => hi rfl (fun e => hn ?_)⟩
  apply p.pair_unique h p.id_tangent
  rw [map_one]
  exact e

/-- Subgroup-valued lower numbering, certified against the defining
valuation-ring test below. -/
def filtration (P : Subgroup G) (r : ℕ) : Subgroup G :=
  if r = 0 then p.D else if r ≤ i.conductor then P else ⊥

theorem groups [IsAlgClosed k] :
    ∃ P H : Subgroup G, Nat.card P = 23 ∧ Nat.card H = 11 ∧ P ≤ p.D ∧ H ≤ p.D ∧
    p.D ≤ Subgroup.normalizer (P : Set G) ∧ Disjoint P H ∧ P ⊔ H = p.D ∧
    (∀ r g, g ∈ p.filtration P r ↔ Infinity.lower p.v r g) ∧
    herbrand (p.filtration P) i.conductor = (i.conductor : ℚ) / 11 ∧
    artin p.act (p.filtration P) i.conductor = 22 + 2*(i.conductor : ℚ) := by
  obtain ⟨P,H,hP,hH,hp,hh,hn,hd,hs,hg⟩ := inertia_split p.D p.inertia_card
  have tr := wild_transitive p.act (i.permutation_injective k p.label) P hP
  refine ⟨P,H,hP,hH,hp,hh,hn,hd,hs,?_,upper_and_conductor p.act p.D P p.inertia_card hP hp tr
    i.conductor _ (by simp [filtration]) (fun n h e => by simp [filtration,e,Nat.ne_of_gt h])
    (fun n h => by simp [filtration,not_le.mpr h,ne_of_gt (Nat.zero_lt_of_lt h)])⟩
  intro r g
  unfold filtration
  split
  · subst r;exact (p.at_zero g).symm
  · rename_i hr
    have le : 1 ≤ r := Nat.pos_of_ne_zero hr
    split
    · rename_i he
      refine ⟨fun h => lower_mono he (p.wild_depth (p.tangent_wild (hp h)
        ((hg g (hp h)).mpr h))).1,fun h => ?_⟩
      obtain ⟨u,hu,heu⟩ := tr 0 (p.act g 0)
      have ht := p.tangent_wild (hp hu) ((hg u (hp hu)).mpr hu)
      rwa [← p.pair_unique ht (p.first_tangent (lower_mono le h)) heu]
    · rename_i he
      rw [Subgroup.mem_bot]
      constructor
      · rintro rfl x a ha
        exact ⟨a,ha,by simp⟩
      · intro h
        by_contra ne
        exact (p.wild_depth (p.first_tangent (lower_mono le h))).2 ne
          (lower_mono (Nat.lt_of_not_ge he) h)

end Mathieu.LocalTails.Tail.InfinityChart
