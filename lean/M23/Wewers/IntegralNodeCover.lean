import M23.Wewers.IntegralAuxNode
import M23.Wewers.IntegralMap

/-! The map at an attachment goes from the node of thickness v(λ)
to the node of thickness 253 v(λ). The two units are mutual inverses. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R]

def Cover (i : Tail) (η b c : R) : Prop :=
  ∃ (hc : ¬ IsUnit c) (hd : ¬ IsUnit (c^253))
    (g : Hat (c^253) hd →+* Hat c hc) (Z W : Hat c hc),
    let a := img c hc (u c)
    let t := img c hc (v c)
    i.NodeSolution (completedResidue c hc) (coeff c hc η) (coeff c hc b) a t Z ∧
    Z*W = 1 ∧ g (img (c^253) hd (u (c^253))) = (a^23*Z)^11 ∧
    g (img (c^253) hd (v (c^253))) = (t^23*W)^11 ∧
    (∀ r, g (coeff (c^253) hd r) = coeff c hc r) ∧
    a*t = coeff c hc c

variable [IsNoetherianRing R] [CharP (ResidueField R) 23] [IsAlgClosed (ResidueField R)]

theorem cover (i : Tail) {η b c : R} (hη : 23 ∣ η-2) (hb : b^i.delta = 1)
    (hn : residue R b ≠ 1) (e : c^(22*i.conductor) = -23) :
    Cover i η b c := by
  have hc : ¬ IsUnit c := by
    rw [← residue_ne_zero_iff_isUnit,not_not]
    apply eq_zero_of_pow_eq_zero (n := 22*i.conductor)
    rw [← map_pow,e,map_neg,map_ofNat]
    simpa using congrArg Neg.neg (CharP.cast_eq_zero (ResidueField R) 23)
  have hd : ¬ IsUnit (c^253) := mt (isUnit_pow_iff (by decide : 253 ≠ 0)).mp hc
  let a := img c hc (u c)
  let t := img c hc (v c)
  let ι := coeff c hc
  let φ := completedResidue c hc
  have ha : φ a = 0 := (completedResidue_of _ _ _).trans (origin_u c hc)
  have ht : φ t = 0 := (completedResidue_of _ _ _).trans (origin_v c hc)
  have hab : a*t = ι c := prod c hc
  have hp : (a*t)^(22*i.conductor) = -23 := by rw [hab,← map_pow,e,map_neg,map_ofNat]
  have hl := map_dvd ι hη
  rw [map_ofNat,map_sub,map_ofNat] at hl
  have h' : (ι b)^i.delta = 1 := by rw [← map_pow,hb,map_one]
  have hn' : φ (ι b) ≠ 1 := (reduce_coeff c hc b).trans_ne hn
  let := complete c hc
  obtain ⟨Z,hZ⟩ := i.solve_node φ (surj c hc) hl h' hn' ha ht hp
  obtain ⟨W,hW,hb'⟩ := hZ.target
  have hprod : (a^23*Z)^11 * (t^23*W)^11 = coeff c hc (c^253) :=
    hb'.trans (by rw [hab,show ι = coeff c hc from rfl,map_pow])
  obtain ⟨g,hg⟩ := node_map c hc (c^253) hd ((a^23*Z)^11) ((t^23*W)^11)
    (by change φ _ = 0; rw [map_pow,map_mul,map_pow,ha];simp)
    (by change φ _ = 0; rw [map_pow,map_mul,map_pow,ht];simp) hprod
  exact ⟨hc,hd,g,Z,W,hZ,hW,hg.1,hg.2.1,hg.2.2,hab⟩

end Mathieu.LocalTails.IntegralNode
