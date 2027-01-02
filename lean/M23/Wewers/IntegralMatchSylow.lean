import M23.Wewers.IntegralMatchGroup
import M23.Wewers.InfinityResult

/-! Conjugate a labelled wild subgroup to the chosen copy. Then
conjugate the complement inside the same inertia group. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Subgroup

private theorem conj_to {G : Type} [Group G] [Finite G] {q : ℕ} [Fact q.Prime]
    {P : Subgroup G} (hp : Nat.card P = q) (h : ¬q^2 ∣ Nat.card G)
    {a : G} (ha : a^q = 1) (hne : a ≠ 1) :
    ∃ u : G, P.map (MulAut.conj u).toMonoidHom = zpowers a := by
  let _ := Fintype.ofFinite P
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card (G := P) q
    (by rw [← Nat.card_eq_fintype_card,hp])
  have pz : zpowers (z : G) = P := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers,orderOf_coe,hz,hp]
  have zq : (z : G)^q = 1 := by
    rw [← hz,← orderOf_coe z]
    exact pow_orderOf_eq_one _
  obtain ⟨u,hu⟩ := exists_conj_mem_zpowers h ha hne zq
  refine ⟨u,eq_of_le_of_card_ge ?_ ?_⟩
  · rw [← pz,MonoidHom.map_zpowers,zpowers_le]
    exact hu
  · rw [card_map_of_injective (MulAut.conj u).injective,hp,
      Nat.card_zpowers,orderOf_eq_prime ha hne]

private theorem conj_inside {J : Subgroup M23} (hj : Nat.card J = 11) (hle : J ≤ inertia)
    (hi : Nat.card inertia = 253) :
    ∃ u ∈ inertia, J.map (MulAut.conj u).toMonoidHom = tame := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let m : inertia := ⟨mu,mu_inertia⟩
  have hm : m^11 = 1 := Subtype.ext mu_power
  have hm' : m ≠ 1 := fun e => mu_nontrivial (congrArg Subtype.val e)
  have hj' : Nat.card (J.subgroupOf inertia) = 11 :=
    (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hj
  obtain ⟨u,hu⟩ := conj_to hj' (by rw [hi];decide) hm hm'
  have h := congrArg (fun K : Subgroup inertia => K.map inertia.subtype) hu
  rw [MonoidHom.map_zpowers,map_map] at h
  refine ⟨u,u.property,?_⟩
  conv_lhs => rw [← map_subgroupOf_eq_of_le hle,map_map]
  exact h

variable {G : Type} [Group G]

/-- Change the labelling only by an inner automorphism of the marked group. -/
theorem align_groups (f : G ≃* M23) {P H D : Subgroup G}
    (hP : Nat.card P = 23) (hH : Nat.card H = 11) (hD : Nat.card D = 253)
    (hd : D = normalizer (P : Set G)) (hh : H ≤ D) :
    ∃ c : M23, let F := (f.trans (MulAut.conj c)).toMonoidHom
               P.map F = wild ∧ H.map F = tame ∧ D.map F = inertia := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hp : Nat.card (P.map f.toMonoidHom) = 23 :=
    (card_map_of_injective f.injective).trans hP
  obtain ⟨a,ha⟩ := conj_to hp (by rw [card_M23];decide) wild_power wild_nontrivial
  let e := f.trans (MulAut.conj a)
  have pe : P.map e.toMonoidHom = wild := by rw [map_map] at ha;exact ha
  have de : D.map e.toMonoidHom = inertia := by
    rw [hd,map_equiv_normalizer_eq,pe]
  have he : H.map e.toMonoidHom ≤ inertia := de ▸ map_mono (f := e.toMonoidHom) hh
  obtain ⟨b,hb,eq⟩ := conj_inside ((card_map_of_injective e.injective).trans hH) he
    (by rw [← de,card_map_of_injective e.injective,hD])
  have comp : (f.trans (MulAut.conj (b*a))).toMonoidHom =
      (MulAut.conj b).toMonoidHom.comp e.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change b*a * f x * (b*a)⁻¹ = b * (a * f x * a⁻¹) * b⁻¹
    group
  refine ⟨b*a,?_⟩
  dsimp only
  rw [comp,← map_map,← map_map,← map_map,pe,de,eq]
  exact ⟨mem_normalizer_iff_map_conj_eq.mp hb,rfl,
    mem_normalizer_iff_map_conj_eq.mp (le_normalizer hb)⟩

end Mathieu.LocalTails.Marking
