import M23.Wewers.CentralAction
import M23.Classes23
import Mathlib.GroupTheory.OrderOfElement

/-! Fix one copy of 23:11 inside M23. The generating permutation μ
conjugates the marked wild generator to its square. The horizontal
automorphism acts on functions, so its inverse has exponent 2^h. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open M23.Kit M23.Data Subgroup

abbrev wild := zpowers G₂
abbrev inertia := normalizer (wild : Set M23)

theorem wild_power : G₂ ^ 23 = 1 := Subtype.ext g₂_pow

theorem wild_nontrivial : G₂ ≠ 1 := fun h => g₂_ne_one (congrArg Subtype.val h)

private theorem mu_exists :
    ∃ m : M23, m^11 = 1 ∧ m ≠ 1 ∧ m * G₂ * m⁻¹ = G₂ ^ 2 := by
  obtain ⟨u,hu,hu',_⟩ := conj23_entry (show 1 < 22 by decide)
  have code' := congrArg Prod.snd (show conj23L.getD 1 idPair = (code u,code u⁻¹) from hu')
  have h : code u⁻¹ = (conj23L.getD 1 idPair).2 := code'.symm
  have h' : code u = (conj23L.getD 1 idPair).1 := (congrArg Prod.fst hu').symm
  refine ⟨(⟨u,hu⟩ : M23)⁻¹,Subtype.ext ?_,?_,Subtype.ext ?_⟩
  · change (u⁻¹)^11 = 1
    rw [← code_inj,code_pow,h,code_one]
    decide +kernel
  · intro e
    have e' : u⁻¹ = 1 := congrArg Subtype.val e
    rw [e',code_one] at h
    exact (by decide +kernel : idCode ≠ (conj23L.getD 1 idPair).2) h
  · change u⁻¹ * g₂ * u⁻¹⁻¹ = g₂^2
    rw [inv_inv,← code_inj,code_mul,code_mul,code_pow,h,h',code_g₂]
    decide +kernel

def mu : M23 := mu_exists.choose

abbrev tame := zpowers mu
def horizontal (j : Position) := (mu ^ jump j)⁻¹

theorem mu_power : mu ^ 11 = 1 := mu_exists.choose_spec.1

theorem mu_nontrivial : mu ≠ 1 := mu_exists.choose_spec.2.1

theorem mu_conj : mu * G₂ * mu⁻¹ = G₂^2 := mu_exists.choose_spec.2.2

theorem mu_inertia : mu ∈ inertia := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  apply eq_of_le_of_card_ge
  · rw [map_le_iff_le_comap,zpowers_le,mem_comap]
    change mu * G₂ * mu⁻¹ ∈ wild
    rw [mu_conj]
    exact npow_mem_zpowers _ _
  · rw [card_map_of_injective (MulAut.conj mu).injective]

theorem horizontal_inertia (j : Position) : horizontal j ∈ inertia :=
  inertia.inv_mem (inertia.pow_mem mu_inertia _)

theorem mu_conj_pow (n : ℕ) :
    mu^n * G₂ * (mu^n)⁻¹ = G₂ ^ (2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = mu^n * (mu * G₂ * mu⁻¹) * (mu^n)⁻¹ := by rw [pow_succ]; group
      _ = (mu^n * G₂ * (mu^n)⁻¹)^2 := by rw [mu_conj,conj_pow]
      _ = _ := by rw [ih,← pow_mul,pow_succ]

theorem horizontal_relation (j : Position) :
    G₂ * horizontal j = horizontal j * G₂ ^ Central.multiplier (11-jump j) := by
  have e : 2^(jump j) % 23 = Central.multiplier (11-jump j) := by
    revert j
    decide +kernel
  unfold horizontal
  rw [← e,← pow_eq_pow_mod _ wild_power,← mu_conj_pow]
  group

/-- The integer exponents at all eleven lifts of each wild mark
give the specified ordered pair of conjugacy classes. -/
theorem ordered (j : Position) (l : Fin 11) :
    let g := G₂ ^ Central.n (11 - jump j) l
    ConjClasses.mk g = C23A ∧ ConjClasses.mk g⁻¹ = C23B ∧ C23A ≠ C23B := by
  intro g
  have e : 2^(Central.index l * jump j) % 23 = Central.n (11 - jump j) l := by
    revert j l
    decide +kernel
  let u := mu^(Central.index l * jump j)
  have eq : u * G₂ * u⁻¹ = g := by
    rw [mu_conj_pow,pow_eq_pow_mod _ wild_power,e]
  rw [C23B_eq_mk_inv]
  refine ⟨?_,?_,C23B_eq_mk_inv ▸ C23A_ne_C23B⟩
  · exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u,eq⟩)).symm
  · refine (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u,?_⟩)).symm
    rw [← eq]
    group

end Mathieu.LocalTails.Marking
