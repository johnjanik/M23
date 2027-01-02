import M23.Transitive
import Mathlib.Tactic.NormNum.Prime
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Identify an inertia subgroup of size 253, once this size has
been proved from the action on the completed local field. -/
set_option autoImplicit false
namespace Mathieu.LocalTails.Infinity
open Subgroup M23.Kit

variable {G : Type} [Group G] [Finite G]

private theorem subgroup_prime (D : Subgroup G) (p : ℕ) (hp : Nat.Prime p)
    (h : p ∣ Nat.card D) : ∃ P : Subgroup G, Nat.card P = p ∧ P ≤ D := by
  let _ := Fintype.ofFinite D
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := D) p (by rwa [← Nat.card_eq_fintype_card])
  exact ⟨zpowers (x : G),by rw [Nat.card_zpowers,Subgroup.orderOf_coe,hx],
    zpowers_le.mpr x.property⟩

omit [Finite G] in
private theorem pow_mem_card {x : G} {P : Subgroup G} (h : x ∈ P) :
    x ^ Nat.card P = 1 :=
  congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,h⟩ : P)))

theorem inertia_split (D : Subgroup G) (hD : Nat.card D = 253) :
    ∃ P H : Subgroup G, Nat.card P = 23 ∧ Nat.card H = 11 ∧ P ≤ D ∧ H ≤ D ∧
      D ≤ normalizer (P : Set G) ∧ Disjoint P H ∧ P ⊔ H = D ∧
      ∀ x ∈ D, x^23=1 ↔ x∈P := by
  obtain ⟨P,hP,pd⟩ := subgroup_prime D 23 (by decide) (by rw [hD]; decide)
  obtain ⟨H,hH,hd⟩ := subgroup_prime D 11 (by decide) (by rw [hD]; decide)
  have pc : Nat.card (P.subgroupOf D) = 23 :=
    (Nat.card_congr (subgroupOfEquivOfLe pd).toEquiv).trans hP
  have pi : (P.subgroupOf D).index = 11 := by
    have ih := (P.subgroupOf D).index_mul_card
    rw [hD,pc] at ih
    omega
  have pn : (P.subgroupOf D).Normal :=
    normal_of_index_eq_minFac_card (by rw [pi,hD]; norm_num)
  have co : Nat.Coprime 23 11 := by decide
  refine ⟨P,H,hP,hH,pd,hd,(normal_subgroupOf_iff_le_normalizer pd).mp pn,?_,?_,?_⟩
  · apply disjoint_def.mpr
    intro x hx hy
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes co
      (orderOf_dvd_iff_pow_eq_one.mpr (hP ▸ pow_mem_card hx))
      (orderOf_dvd_iff_pow_eq_one.mpr (hH ▸ pow_mem_card hy)))
  · apply eq_of_le_of_card_ge (sup_le pd hd)
    rw [hD]
    exact Nat.le_of_dvd Nat.card_pos (co.mul_dvd_of_dvd_of_dvd
      (hP ▸ card_dvd_of_le le_sup_left) (hH ▸ card_dvd_of_le le_sup_right))
  · intro x hx
    refine ⟨fun he => ?_, fun h => hP ▸ pow_mem_card h⟩
    let f := QuotientGroup.mk' (P.subgroupOf D)
    let y : D := ⟨x,hx⟩
    have hp : f y ^ 23 = 1 := by rw [← map_pow,show y ^ 23 = 1 from Subtype.ext he,map_one]
    have hq : f y ^ 11 = 1 := by rw [← pi,index_eq_card]; exact pow_card_eq_one'
    have ho := Nat.eq_one_of_dvd_coprimes co (orderOf_dvd_iff_pow_eq_one.mpr hp)
      (orderOf_dvd_iff_pow_eq_one.mpr hq)
    exact (QuotientGroup.eq_one_iff (N := P.subgroupOf D) y).mp (orderOf_eq_one_iff.mp ho)

theorem inertia_normalizer (e : G ≃* Mathieu.M23) (D P : Subgroup G)
    (hD : Nat.card D = 253) (hP : Nat.card P = 23)
    (hle : D ≤ normalizer (P : Set G)) : D = normalizer (P : Set G) := by
  let _ := Fintype.ofFinite P
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := P) 23
    (by rw [← Nat.card_eq_fintype_card,hP])
  let j : G →* P23 := M23.subtype.comp e.toMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have xne : (x : G) ≠ 1 := by rw [Ne,← orderOf_eq_one_iff,Subgroup.orderOf_coe,hx]; decide
  have xp : (x : G) ^ 23 = 1 := hP ▸ pow_mem_card x.property
  have xpow : j x ^ 23 = 1 := by rw [← map_pow,xp,map_one]
  obtain ⟨a,ha,n,hn⟩ := exists_conj_pow_g₂ (e x).property xpow
  let f := (MulAut.conj a).toMonoidHom.comp j
  have hf : Function.Injective f := (MulAut.conj a).injective.comp hj
  have gmem : g₂ ∈ P.map f := by
    have hm : f x ∈ zpowers g₂ := by
      change a * (e x).val * a⁻¹ ∈ zpowers g₂
      rw [hn]
      exact Subgroup.npow_mem_zpowers g₂ n
    have h1 : f x ≠ 1 := fun h => xne (hf (h.trans (map_one f).symm))
    exact (zpowers_le.mpr (show f x ∈ P.map f from ⟨_,x.property,rfl⟩))
      (mem_zpowers_symm g₂_pow hm h1)
  have heq : zpowers g₂ = P.map f := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr gmem)
    rw [Nat.card_zpowers,orderOf_eq_prime g₂_pow g₂_ne_one,
      card_map_of_injective hf,hP]
  let N := normalizer (P : Set G)
  have m (y : N) : f y ∈ Nrm := by
    refine ⟨M23.mul_mem (M23.mul_mem ha (e y).property) (M23.inv_mem ha),?_⟩
    obtain ⟨z,hz,eq⟩ := gmem
    rw [heq,← eq,← map_inv,← map_mul,← map_mul]
    exact ⟨_,(mem_normalizer_iff.mp y.property z).mp hz,rfl⟩
  apply eq_of_le_of_card_ge hle
  rw [hD,← card_Nrm]
  exact Nat.card_le_card_of_injective (fun y : N => (⟨f y,m y⟩ : Nrm))
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

theorem wild_transitive (π : G →* Equiv.Perm (Fin 23)) (hπ : Function.Injective π)
    (P : Subgroup G) (hP : Nat.card P = 23) :
    ∀ x y : Fin 23, ∃ σ ∈ P, π σ x = y := by
  let _ := Fintype.ofFinite P
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := P) 23
    (by rw [← Nat.card_eq_fintype_card,hP])
  have xp : (x : G) ^ 23 = 1 := hP ▸ pow_mem_card x.property
  have hx' : Is23 (π x) := by
    refine ⟨by rw [← map_pow,xp,map_one],fun he => ?_⟩
    have he' : (x : G) = 1 := hπ (he.trans (map_one π).symm)
    exact (by decide : (23 : ℕ) ≠ 1)
      (hx.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext he')))
  intro a b
  obtain ⟨j,_,hj⟩ := hx'.reach a b
  exact ⟨_,P.pow_mem x.property j,by rw [map_pow,hj]⟩

end Mathieu.LocalTails.Infinity
