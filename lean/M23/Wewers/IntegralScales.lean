import M23.Wewers.TwoTails
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! The four scales in one discrete value group. The earlier choice
of a root of every positive order is impossible over a DVR. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open IsLocalRing IsDiscreteValuationRing Central

variable {R : Type} [CommRing R] [IsDomain R]

theorem Central.no_unbounded_scales [CharZero R] [IsDiscreteValuationRing R]
    [CharP (ResidueField R) 23] :
    ¬ (∀ h : ℕ, 0 < h → ∃ a : R, a^(22*h) = -23) := by
  intro all
  obtain ⟨π,hπ⟩ := exists_irreducible R
  have nz : (-23 : R) ≠ 0 := by norm_num
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible nz hπ
  obtain ⟨a,ha⟩ := all (n+1) (Nat.succ_pos _)
  have hp : (23 : ResidueField R) = 0 := by simpa using CharP.cast_eq_zero (ResidueField R) 23
  have hmem : a ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    apply eq_zero_of_pow_eq_zero (n := 22*(n+1))
    rw [← map_pow,ha,map_neg,map_ofNat,hp,neg_zero]
  rw [(irreducible_iff_uniformizer π).mp hπ,Ideal.mem_span_singleton] at hmem
  have hn := addVal_le_iff_dvd.mpr (pow_dvd_pow_of_dvd hmem (22*(n+1)))
  rw [ha,hu,hπ.addVal_pow,addVal_def' _ hπ] at hn
  have : 22*(n+1) ≤ n := by exact_mod_cast hn
  omega

omit [IsDomain R] in
theorem Central.compatible_scales (π : R) (he : π^18480 = -23)
    (h : ℕ) (hd : 22*h ∣ 18480) : (π^(840/h))^(22*h) = -23 := by
  have hh : h ∣ 840 := (Nat.mul_dvd_mul_iff_left (show 0 < 22 by decide)).mp hd
  rw [← pow_mul,mul_left_comm,Nat.div_mul_cancel hh]
  exact he

namespace Tail

def scale (i : Tail) (π : R) := π^(840/i.conductor)

omit [IsDomain R] in
theorem scale_power (i : Tail) {π : R} (he : π^18480 = -23) :
    (i.scale π)^(22*i.conductor) = -23 :=
  compatible_scales π he _ (by cases i <;> decide)

omit [IsDomain R] in
theorem same_wild_scale (i : Tail) (π : R) : (i.scale π)^i.conductor = π^840 := by
  rw [scale,← pow_mul,Nat.div_mul_cancel (show i.conductor ∣ 840 by cases i <;> decide)]

variable [IsLocalRing R] [CharP (ResidueField R) 23]

omit [IsDomain R] in
theorem exact_transform {η ζ π : R} (he : π^18480 = -23) (hη : 23 ∣ η-2)
    (hζ : IsPrimitiveRoot ζ 12) (hz : IsPrimitiveRoot (IsLocalRing.residue R ζ) 12) (j : Position)
    (i : Tail) (hd : i.delta = 11-jump j) :
    ∃ D L, i.Transform η (ζ^exponent j) (i.scale π) (IsLocalRing.residue R) D L := by
  have hc : (ζ^exponent j)^i.delta = 1 := by
    obtain ⟨a,ha⟩ := (show ∀ l, 12 ∣ exponent l * (11 - jump l) by decide) j
    rw [hd,← pow_mul,ha,pow_mul,hζ.pow_eq_one,one_pow]
  have hn : IsLocalRing.residue R (ζ^exponent j) ≠ 1 := by
    rw [map_pow]; exact (location_signature hz j).1
  apply i.transform hη hc _ hn (i.scale_power he)
  apply eq_zero_of_pow_eq_zero (n := 22*i.conductor)
  rw [← map_pow,i.scale_power he,map_neg,map_ofNat]
  simpa using congrArg Neg.neg (CharP.cast_eq_zero (ResidueField R) 23)
end Tail
end Mathieu.LocalTails
