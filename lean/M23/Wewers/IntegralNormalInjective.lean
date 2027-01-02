import M23.Wewers.IntegralNormal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.HasGoingUp

/-! Both completed nodes have the same finite Krull dimension. A finite
map between them has zero kernel since strict chains of primes contract
strictly along integral maps. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode

section
variable {A B : Type} [CommRing A] [CommRing B]

private theorem strict_contract [Algebra A B] [Algebra.IsIntegral A B] :
    StrictMono (PrimeSpectrum.comap (algebraMap A B)) := by
  intro p q hpq
  exact Ideal.IsIntegral.under_lt_under (R := A) (show p.asIdeal < q.asIdeal from hpq)

private theorem integral_dim [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    ringKrullDim A = ringKrullDim B := by
  apply le_antisymm _ (Order.krullDim_le_of_strictMono _ strict_contract)
  refine iSup_le fun l ↦ ?_
  obtain ⟨P,hP,hlo⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver B)).some
  obtain ⟨L,hL,-⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact hL ▸ Order.LTSeries.length_le_krullDim L

theorem finite_injective_of_equal_dim [IsDomain A] [FiniteRingKrullDim B]
    (hd : ringKrullDim A = ringKrullDim B)
    {g : A →+* B} (hf : g.Finite) : Function.Injective g := by
  let := g.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf.to_isIntegral⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  let l := LTSeries.longestOf (PrimeSpectrum B)
  let m := l.map (PrimeSpectrum.comap g) (strict_contract (A := A) (B := B))
  let p : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  have hp : p < m.head := by
    change (⊥ : Ideal A) < Ideal.comap g l.head.asIdeal
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hn)
      (fun x hx ↦ Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hx).symm ▸ l.head.asIdeal.zero_mem))
  have h := Order.LTSeries.length_le_krullDim (m.cons p hp)
  simp only [RelSeries.cons_length] at h
  change ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A at h
  rw [hd,ringKrullDim,Order.krullDim_eq_length_of_finiteDimensionalOrder] at h
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp h)

end

open IsLocalRing Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]

theorem hat_dimension (c : R) (hc : ¬ IsUnit c) :
    ringKrullDim (Hat c hc) = ringKrullDim (PowerSeries R) := by
  let p := (relation c).map Polynomial.coeToPowerSeries.ringHom
  obtain ⟨hm,hd⟩ := monic c
  have hm' : p.Monic := hm.map _
  have hd' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by
    unfold p
    rw [hm.natDegree_map,hd]
    decide)
  have : Module.Finite (PowerSeries R) (AdjoinRoot p) := hm'.finite_adjoinRoot
  have : FaithfulSMul (PowerSeries R) (AdjoinRoot p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (AdjoinRoot.of.injective_of_monic_of_degree_pos hm' hd')
  exact (power_equiv c hc).ringKrullDim.trans
    (integral_dim (A := PowerSeries R) (B := AdjoinRoot p)).symm

theorem hat_injective {c d : R} {hc : ¬ IsUnit c} {hd : ¬ IsUnit d}
    (hc0 : c ≠ 0) (h2 : IsUnit (2 : R)) {g : Hat c hc →+* Hat d hd} (hfin : g.Finite) :
    Function.Injective g := by
  have := (hat_normal c hc hc0 h2).1
  have : FiniteRingKrullDim (Hat d hd) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top,hat_dimension]
    exact ⟨ringKrullDim_ne_bot,ringKrullDim_ne_top⟩
  exact finite_injective_of_equal_dim ((hat_dimension c hc).trans (hat_dimension d hd).symm) hfin

end Mathieu.LocalTails.IntegralNode
