import M23.Wewers.InfinitySubstitution
import Mathlib.FieldTheory.Galois.Basic

/-! A place specified by a Laurent-series embedding. The lower groups
test all integral elements of the original field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra F E]
abbrev Fr (k : Type) [Field k] := FractionRing (PowerSeries k)
def inc (k : Type) [Field k] : PowerSeries k →+* Fr k := algebraMap _ _

theorem inc_inj (k : Type) [Field k] : Function.Injective (inc k) :=
  IsFractionRing.injective _ _

theorem inc_ne {f : PowerSeries k} (hf : f ≠ 0) : inc k f ≠ 0 :=
  fun h => hf (inc_inj k (h.trans (map_zero _).symm))

/-- Pull back the integral series. -/
def integral (v : E →+* Fr k) (x : E) := ∃ a, v x = inc k a

def decomposition (F : Type) [Field F] [Algebra F E] (v : E →+* Fr k) :
    Subgroup (E ≃ₐ[F] E) where
  carrier := {g | ∀ x, integral v (g x) ↔ integral v x}
  one_mem' := fun _ => Iff.rfl
  mul_mem' {g h} hg hh := fun x => (hg (h x)).trans (hh x)
  inv_mem' {g} hg := fun x => by simpa using (hg (g⁻¹ x)).symm

/-- Congruence modulo the (r+1)st power of the chosen uniformizer.
We use this with an embedding whose image contains an order-one series. -/
def lower (v : E →+* Fr k) (r : ℕ) (g : E ≃ₐ[F] E) : Prop :=
  ∀ x : E, ∀ a, v x = inc k a → ∃ b, v (g x) = inc k b ∧ (X : PowerSeries k)^(r+1) ∣ b-a

theorem lower_mono {v : E →+* Fr k} {g : E ≃ₐ[F] E} {r m : ℕ} (hm : m ≤ r)
    (h : lower v r g) : lower v m g := by
  intro x a ha
  obtain ⟨b,hb,hc⟩ := h x a ha
  exact ⟨b,hb,(pow_dvd_pow _ (Nat.succ_le_succ hm)).trans hc⟩

theorem lower_decomposition [Finite (E ≃ₐ[F] E)] {v : E →+* Fr k}
    {g : E ≃ₐ[F] E} {r : ℕ} (h : lower v r g) : g ∈ decomposition F v := by
  have hu : ∀ x, integral v x → integral v (g x) := by
    rintro x ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := h x a ha
    exact ⟨b,hb⟩
  intro x
  refine ⟨fun hx => ?_, hu _⟩
  have up (n : ℕ) : integral v ((g^n) (g x)) := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ']; exact hu _ ih
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  have he : g^n * g = 1 := by rw [← pow_succ,← Nat.succ_eq_add_one,← hn,pow_orderOf_eq_one]
  have := up n
  change integral v ((g^n * g) x) at this
  rwa [he,AlgEquiv.one_apply] at this

theorem residue_of_decomp (v : E →+* Fr k)
    (constants : ∀ a : k, ∃ b : F, v (algebraMap F E b) = inc k (C a))
    {g : E ≃ₐ[F] E} (hg : g ∈ decomposition F v)
    (x : E) (a b : PowerSeries k) (ha : v x = inc k a) (hb : v (g x) = inc k b) :
    constantCoeff b = constantCoeff a := by
  obtain ⟨c,hc⟩ := constants (constantCoeff a)
  let y := x - algebraMap F E c
  have hy : v y = inc k (a - C (constantCoeff a)) := by
    rw [show y = _ from rfl,map_sub,ha,hc,map_sub]
  have hy' : v (g y) = inc k (b - C (constantCoeff a)) := by
    rw [show y = _ from rfl,map_sub,g.commutes,map_sub,hb,hc,map_sub]
  by_contra h
  have hu : IsUnit (b - C (constantCoeff a)) := by
    rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr h
  have hn : y ≠ 0 := fun hz => hu.ne_zero (inc_inj k
    (hy'.symm.trans (by rw [hz,map_zero,map_zero,map_zero])))
  let _ := hu.invertible
  have hi : integral v (g y⁻¹) := by
    refine ⟨⅟ (b - C (constantCoeff a)),?_⟩
    rw [map_inv₀,map_inv₀,hy']
    apply inv_eq_of_mul_eq_one_left
    rw [← map_mul,invOf_mul_self,map_one]
  obtain ⟨z,hz⟩ := (hg y⁻¹).mp hi
  have eq : (a - C (constantCoeff a))*z = 1 := by
    apply inc_inj k
    rw [map_mul,← hy,← hz,← map_mul,mul_inv_cancel₀ hn,map_one,map_one]
  simpa using congrArg constantCoeff eq

theorem lower_zero_iff [Finite (E ≃ₐ[F] E)] (v : E →+* Fr k)
    (constants : ∀ a : k, ∃ b : F, v (algebraMap F E b) = inc k (C a))
    (g : E ≃ₐ[F] E) : lower v 0 g ↔ g ∈ decomposition F v := by
  refine ⟨lower_decomposition, fun hg x a ha => ?_⟩
  obtain ⟨b,hb⟩ := (hg x).mpr ⟨a,ha⟩
  refine ⟨b,hb,?_⟩
  rw [pow_one,X_dvd_iff,map_sub,sub_eq_zero]
  exact residue_of_decomp v constants hg x a b ha hb

end Mathieu.LocalTails.Infinity
