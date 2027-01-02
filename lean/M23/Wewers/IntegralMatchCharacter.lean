import M23.Wewers.IntegralMatchSylow

/-! Recover the tame character from the conjugation on the chosen
wild generator. The sign uses left composition of field automorphisms. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
namespace Marking
open Subgroup

theorem horizontal_eq (j : Position) : horizontal j = mu^(11-jump j) := by
  have h : jump j ≤ 11 := by unfold jump;split <;> decide
  rw [horizontal,inv_eq_iff_mul_eq_one,← pow_add,Nat.add_sub_of_le h,mu_power]

theorem horizontal_generates (j : Position) : zpowers (horizontal j) = tame := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hj : (11-jump j) % 11 ≠ 0 := by revert j;decide
  have ord : orderOf mu = 11 := orderOf_eq_prime mu_power mu_nontrivial
  have hn : horizontal j ≠ 1 := by
    rw [horizontal_eq,Ne,← orderOf_dvd_iff_pow_eq_one,ord]
    exact fun h => hj (Nat.mod_eq_zero_of_dvd h)
  have hp : horizontal j^11 = 1 := by
    rw [horizontal_eq,← pow_mul,mul_comm,pow_mul,mu_power,one_pow]
  apply eq_of_le_of_card_ge (zpowers_le.mpr ?_)
  · rw [tame,Nat.card_zpowers,Nat.card_zpowers,orderOf_eq_prime hp hn,ord]
  · rw [horizontal_eq]
    exact npow_mem_zpowers _ _

end Marking

namespace Tail.InfinityChart
open PowerSeries Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)
variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

/-- The images specify the actual subgroups of the marked Mathieu
group. In particular the two stabilizers can be compared elementwise. -/
structure Aligned (p : i.InfinityChart k) (P H : Subgroup G) (F : G ≃* M23) : Prop where
  ram : p.Ramification P H
  wild_image : P.map F.toMonoidHom = wild
  tame_image : H.map F.toMonoidHom = tame
  inertia_image : p.D.map F.toMonoidHom = inertia

theorem Ramification.align (h : p.Ramification P H) (f : G ≃* M23) :
    ∃ c : M23, p.Aligned P H (f.trans (MulAut.conj c)) := by
  obtain ⟨c,hp,hh,hd⟩ := align_groups f h.wild h.tame h.card (h.normalizer f)
    (show H ≤ p.D from h.generate ▸ (le_sup_right : H ≤ P ⊔ H))
  exact ⟨c,h,hp,hh,hd⟩

omit [CharP k 23] in
theorem shift_one (p : i.InfinityChart k) : p.shift 1 = 0 := by
  simp [shift,p.zero]

theorem shift_power (p : i.InfinityChart k) {u : G} (hu : Infinity.lower p.v 1 u) (n : ℕ) :
    p.shift (u^n) = (n : k) * p.shift u := by
  induction n with
  | zero => rw [pow_zero,p.shift_one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have h : p.shift (u*u^n) = p.shift (u^n) + p.shift u := by
      rw [shift,map_mul]
      exact p.wild_translation hu _
    rw [pow_succ',h,ih,Nat.cast_succ,add_mul,one_mul]

variable {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

theorem Aligned.wild_generator (h : p.Aligned P H F) :
    ∃ u : p.D, u.val ∈ P ∧ F u.val = G₂ ∧ Infinity.lower p.v 1 u.val ∧ p.shift u.val ≠ 0 := by
  have hm : G₂ ∈ P.map F.toMonoidHom := by rw [h.wild_image];exact Subgroup.mem_zpowers _
  obtain ⟨x,hx,he⟩ := hm
  have hp : P ≤ p.D := h.ram.generate ▸ (le_sup_left : P ≤ P ⊔ H)
  let u : p.D := ⟨x,hp hx⟩
  have hl := (p.character_kernel u).mp ((h.ram.kernel u).mpr hx)
  refine ⟨u,hx,he,hl,fun hz => wild_nontrivial ?_⟩
  have h1 := (p.character_kernel 1).mp (map_one _)
  have e : x = 1 := p.shift_injective hl h1 (hz.trans p.shift_one.symm)
  exact he.symm.trans (by rw [e,map_one])

theorem Aligned.character_power (h : p.Aligned P H F) (g : p.D) (n : ℕ)
    (hg : F g.val = mu^n) :
    p.character g ^ i.conductor = (2 : k)^n := by
  obtain ⟨u,_,he,hl,hz⟩ := h.wild_generator
  have e : g.val * u.val * g.val⁻¹ = u.val ^ (2^n) := by
    apply F.injective
    rw [map_mul,map_mul,map_inv,map_pow,hg,he,mu_conj_pow]
  have h' := p.conjugation g hl
  rw [e,p.shift_power hl,Nat.cast_pow,Nat.cast_ofNat] at h'
  exact mul_right_cancel₀ hz h'.symm

theorem Aligned.horizontal_generator (h : p.Aligned P H F) (j : Position) :
    ∃ g : p.D, g.val ∈ H ∧ F g.val = horizontal j ∧
      p.character g ^ i.conductor = (2 : k)^(11 - jump j) := by
  have hm : horizontal j ∈ tame := by
    rw [← horizontal_generates j]
    exact Subgroup.mem_zpowers _
  rw [← h.tame_image] at hm
  obtain ⟨x,hx,he⟩ := hm
  have hh : H ≤ p.D := h.ram.generate ▸ (le_sup_right : H ≤ P ⊔ H)
  let g : p.D := ⟨x,hh hx⟩
  exact ⟨g,hx,he,h.character_power g _ (he.trans (horizontal_eq j))⟩

end Tail.InfinityChart
end Mathieu.LocalTails
