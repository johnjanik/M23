import M23.Wewers.GlobalStalkGerm

/-! The fixed central coordinate is the eleventh power. The prescribed
map to the target factors through a further degree-23 purely inseparable
map, which is strict even on the affine line. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Infinity Polynomial
open scoped IntermediateField
variable {k : Type} [Field k]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "B" => Algebra.adjoin k {(RatFunc.X : RatFunc k)^11}
local notation "D" => Algebra.adjoin k {(RatFunc.X : RatFunc k)^253}

theorem central_fixed {u : k} (hu : IsPrimitiveRoot u 11) (x : A)
    (hx : PowerSeries.rescale u (localSeries (atZero k) (onLine k x)) =
      localSeries (atZero k) (onLine k x)) : x.val ∈ B := by
  obtain ⟨f,hf⟩ := polynomial_reg x
  have e : algebraMap k[X] (RatFunc k) f = x.val :=
    (atZero k).injective ((atZero_poly f).trans hf.symm)
  have hs : localSeries (atZero k) (onLine k x) = (↑f : PowerSeries k) :=
    inc_inj k ((inc_localSeries _ _).trans hf)
  rw [hs] at hx
  have hd (n : ℕ) (hn : n ∈ f.support) : 11 ∣ n := by
    have h := congrArg (PowerSeries.coeff n) hx
    rw [PowerSeries.coeff_rescale,coeff_coe] at h
    exact hu.dvd_of_pow_eq_one n (mul_right_cancel₀ (mem_support_iff.mp hn)
      (h.trans (one_mul _).symm))
  rw [← e,as_sum_support_C_mul_X_pow f,map_sum]
  apply Subalgebra.sum_mem
  intro n hn
  obtain ⟨r,hr⟩ := hd n hn
  rw [map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,hr,pow_mul]
  exact (B).mul_mem ((B).algebraMap_mem _) ((B).pow_mem (Algebra.self_mem_adjoin_singleton k _) _)

theorem polyPower_range (a : RatFunc k) :
    a ∈ D ↔ ∃ x : A, (polyPower k x).val = a := by
  rw [← power_X k,← AlgHom.map_adjoin_singleton]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨⟨x,hx⟩,he⟩
  rintro ⟨x,hx⟩
  exact ⟨x.val,x.property,hx⟩

theorem central_strict : (RatFunc.X : RatFunc k)^11 ∉ D := by
  intro h
  have H : k⟮(RatFunc.X : RatFunc k)^11⟯ = k⟮(RatFunc.X : RatFunc k)^253⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact Algebra.adjoin_singleton_le (R := k)
        (S := k⟮(RatFunc.X : RatFunc k)^253⟯.toSubalgebra)
        (IntermediateField.mem_adjoin_simple_self k _) h
    · rw [show (RatFunc.X : RatFunc k)^253 = (RatFunc.X^11)^23 by rw [← pow_mul]]
      exact (k⟮(RatFunc.X : RatFunc k)^11⟯).pow_mem
        (IntermediateField.mem_adjoin_simple_self k _) 23
  have hd := Central.reduced_degree k 11
  rw [H,Central.reduced_degree] at hd
  exact (by decide : (253 : ℕ) ≠ 11) hd

theorem central_pure [CharP k 23] (a : RatFunc k) (ha : a ∈ B) : a^23 ∈ D := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = RatFunc.X^11 := hx
    rw [← pow_mul]
    exact Algebra.self_mem_adjoin_singleton k _
  | algebraMap r =>
    rw [← map_pow]
    exact (D).algebraMap_mem _
  | add x y _ _ hx hy =>
    rw [add_pow_char]
    exact (D).add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [mul_pow]
    exact (D).mul_mem hx hy

end Mathieu.LocalTails.Marking
