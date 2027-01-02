import M23.Wewers.IntegralMatchCharacter

/-!
Both tail stabilizers can be marked by the same wild and tame subgroups.
The two horizontal characters are opposite. On the central component
the corresponding coordinates are a and a⁻¹ and transform by 2 and 2⁻¹.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {k : Type} [Field k] [CharP k 23]

omit [CharP k 23] in
private theorem power_injective (i : Tail) {x y : k} (hx : x^11 = 1) (hy : y^11 = 1)
    (h : x^i.conductor = y^i.conductor) : x = y := by
  obtain ⟨m,hm⟩ : ∃ m : Fin 11, (i.conductor * m.val) % 11 = 1 := by
    cases i <;> decide
  have he := congrArg (fun z : k => z ^ m.val) h
  rwa [← pow_mul,← pow_mul,pow_eq_pow_mod _ hx,pow_eq_pow_mod _ hy,hm,pow_one,pow_one] at he

private theorem two_primitive (j : Position) :
    ((2 : k)⁻¹)^(primitive j).conductor = 2^(11-jump j) := by
  have h : jump j ≤ 11 := by unfold jump;split <;> decide
  rw [(jumps j).1,inv_pow]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add,Nat.add_sub_of_le h]
  exact (Central.primitive_two (K := k)).pow_eq_one

private theorem two_fresh (j : Position) :
    (2 : k)^(fresh j).conductor = 2^(11-jump j) := by
  have e : 22 - jump j = 11 + (11-jump j) := by revert j;decide
  rw [(jumps j).2,e,pow_add,(Central.primitive_two (K := k)).pow_eq_one,one_mul]

section Primitive
variable {j : Position} {p : (primitive j).InfinityChart k}
local notation "G" => AlgEquiv (RatFunc k) (Closure (primitive j) k) (Closure (primitive j) k)

theorem Ramification.mark_primitive {P H : Subgroup G} (h : p.Ramification P H)
    (f : G ≃* M23) :
    ∃ (c : M23) (g : p.D), let F := f.trans (MulAut.conj c)
      p.Aligned P H F ∧ g.val ∈ H ∧ F g.val = horizontal j ∧
      p.character g = (2 : k)⁻¹ := by
  obtain ⟨c,hc⟩ := h.align f
  obtain ⟨g,hg,he,ht⟩ := hc.horizontal_generator j
  refine ⟨c,g,hc,hg,he,power_injective (primitive j) (p.character_spec g).1 ?_
    (ht.trans (two_primitive j).symm)⟩
  rw [inv_pow,(Central.primitive_two (K := k)).pow_eq_one,inv_one]

end Primitive

section Fresh
variable {j : Position} {p : (fresh j).InfinityChart k}
local notation "G" => AlgEquiv (RatFunc k) (Closure (fresh j) k) (Closure (fresh j) k)

theorem Ramification.mark_fresh {P H : Subgroup G} (h : p.Ramification P H)
    (f : G ≃* M23) :
    ∃ (c : M23) (g : p.D), let F := f.trans (MulAut.conj c)
      p.Aligned P H F ∧ g.val ∈ H ∧ F g.val = horizontal j ∧
      p.character g = (2 : k) := by
  obtain ⟨c,hc⟩ := h.align f
  obtain ⟨g,hg,he,ht⟩ := hc.horizontal_generator j
  exact ⟨c,g,hc,hg,he,power_injective (fresh j) (p.character_spec g).1
    (Central.primitive_two (K := k)).pow_eq_one (ht.trans (two_fresh j).symm)⟩

end Fresh

end Mathieu.LocalTails.Tail.InfinityChart
