import M23.Wewers.InfinityFiltration

/-! The cotangent character and conjugation on wild translations.
All formulas use the action on field elements, with left composition. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)

def character : p.D →* k where
  toFun g := (p.scalar g.property).choose
  map_one' := (p.scalar (1 : p.D).property).choose_spec.2.unique p.id_tangent p.uniform
  map_mul' g h := (p.scalar (g*h).property).choose_spec.2.unique
    ((p.scalar g.property).choose_spec.2.mul (p.scalar h.property).choose_spec.2) p.uniform

theorem character_spec (g : p.D) :
    p.character g ^ 11 = 1 ∧ Tangent p.v g.val (p.character g) :=
  (p.scalar g.property).choose_spec

theorem character_range (a : k) : a ∈ Set.range p.character ↔ a^11 = 1 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (p.character_spec g).1
  · intro ha
    obtain ⟨g,hg,_,ht,_⟩ := p.realize 0 a ha
    exact ⟨⟨g,hg⟩,(p.character_spec ⟨g,hg⟩).2.unique ht p.uniform⟩

theorem character_kernel (g : p.D) :
    p.character g = 1 ↔ Infinity.lower p.v 1 g.val := by
  have h := (p.character_spec g).2
  refine ⟨fun e => ?_,fun hg => h.unique (p.first_tangent hg) p.uniform⟩
  rw [e] at h
  exact lower_mono i.conductor_pos (p.wild_depth h).1

def shift (g : G) := constantCoeff (p.c (p.act g 0))

theorem wild_translation {g : G} (hg : Infinity.lower p.v 1 g) (j : Fin 23) :
    constantCoeff (p.c (p.act g j)) = constantCoeff (p.c j) + p.shift g := by
  have h := p.affine_action (p.first_tangent hg) j 0
  rw [one_pow,one_mul,p.zero,map_zero constantCoeff,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem shift_injective {g h : G} (hg : Infinity.lower p.v 1 g)
    (hh : Infinity.lower p.v 1 h) (e : p.shift g = p.shift h) : g = h :=
  p.pair_unique (p.first_tangent hg) (p.first_tangent hh) (p.distinct e)

theorem conjugation (g : p.D) {u : G} (hu : Infinity.lower p.v 1 u) :
    p.shift (g.val * u * g.val⁻¹) = p.character g ^ i.conductor * p.shift u := by
  obtain ⟨ht,hg⟩ := p.character_spec g
  let j := p.act g.val⁻¹ 0
  have hj : p.act g.val j = 0 := by
    unfold j
    rw [map_inv]
    exact Equiv.apply_symm_apply _ _
  have h := p.affine_action hg (p.act u j) j
  rw [hj,p.zero,map_zero,sub_zero,p.wild_translation hu,add_sub_cancel_left,
    pow_add,depth,pow_mul,ht,one_pow,one_mul] at h
  unfold shift
  rw [map_mul,map_mul]
  exact h

end Mathieu.LocalTails.Tail.InfinityChart
