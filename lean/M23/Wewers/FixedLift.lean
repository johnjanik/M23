import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.Galois.Basic

/-!
Lift a finite group of ring automorphisms to the fraction field.
The fixed field is part of the construction. The argument does not
identify it with a separately prescribed field of parameters.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.FixedLift
variable {G B : Type*} [Group G] [CommRing B] (ρ : G →* (B ≃+* B))

def lift : G →* (FractionRing B ≃+* FractionRing B) :=
  (IsFractionRing.ringEquivOfRingEquivHom B (FractionRing B)).comp ρ

theorem lift_algebraMap (g : G) (b : B) :
    lift ρ g (algebraMap B (FractionRing B) b) = algebraMap B (FractionRing B) (ρ g b) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (ρ g) b

theorem lift_injective (hρ : Function.Injective ρ) : Function.Injective (lift ρ) :=
  (IsFractionRing.ringEquivOfRingEquivHom_injective B (FractionRing B)).comp hρ

@[instance_reducible] def action : MulSemiringAction G (FractionRing B) :=
  MulSemiringAction.compHom _ (lift ρ)

theorem faithful (hρ : Function.Injective ρ) :
    letI := action ρ
    FaithfulSMul G (FractionRing B) := by
  let := action ρ
  exact ⟨fun {_ _} he => lift_injective ρ hρ (RingEquiv.ext he)⟩

variable [IsDomain B]

def base : Subfield (FractionRing B) :=
  letI := action ρ
  FixedPoints.subfield G (FractionRing B)

theorem mem_base (x : FractionRing B) :
    x ∈ base ρ ↔ ∀ g, lift ρ g x = x := Iff.rfl

theorem algebraMap_mem_base (b : B) :
    algebraMap B (FractionRing B) b ∈ base ρ ↔ ∀ g, ρ g b = b := by
  rw [mem_base]
  simp only [lift_algebraMap, (IsFractionRing.injective B (FractionRing B)).eq_iff]

variable [Finite G]

/-- The Galois group acts by the given ring automorphisms on the embedded ring. -/
def groupEquiv (hρ : Function.Injective ρ) :
    G ≃* (FractionRing B ≃ₐ[base ρ] FractionRing B) :=
  letI := action ρ
  have := faithful ρ hρ
  FixedPoints.toAlgAutMulEquiv G (FractionRing B)

theorem groupEquiv_apply (hρ : Function.Injective ρ) (g : G) (x : FractionRing B) :
    groupEquiv ρ hρ g x = lift ρ g x := rfl

theorem cover (hρ : Function.Injective ρ) :
    IsGalois (base ρ) (FractionRing B) ∧
    Module.finrank (base ρ) (FractionRing B) = Nat.card G ∧
    ∃ e : G ≃* (FractionRing B ≃ₐ[base ρ] FractionRing B),
      ∀ g b, e g (algebraMap B (FractionRing B) b) = algebraMap B (FractionRing B) (ρ g b) := by
  let := action ρ
  have := faithful ρ hρ
  refine ⟨IsGalois.of_fixed_field (FractionRing B) G, ?_, groupEquiv ρ hρ, lift_algebraMap ρ⟩
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card G (FractionRing B)

/-- Multiplying a denominator by all its other translates gives an
invariant denominator. The resulting numerator is then invariant too. -/
theorem invariant_fraction {x : FractionRing B} (hx : x ∈ base ρ) :
    ∃ a b : B, b ≠ 0 ∧ (∀ g, ρ g a = a) ∧ (∀ g, ρ g b = b) ∧
      algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) b = x := by
  let := Fintype.ofFinite G
  let ι := algebraMap B (FractionRing B)
  have hi : Function.Injective ι := IsFractionRing.injective B _
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective B x
  have hn := nonZeroDivisors.ne_zero hv
  have hn' := (map_ne_zero_iff ι hi).mpr hn
  let b := ∏ g : G, ρ g v
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ =>
    (map_ne_zero_iff _ (ρ g).injective).mpr hn
  have hb' (g : G) : ρ g b = b := by
    unfold b
    rw [map_prod]
    calc
      _ = ∏ s : G, ρ (g * s) v :=
        Finset.prod_congr rfl fun s _ => by rw [map_mul]; rfl
      _ = _ := Equiv.prod_comp (Equiv.mulLeft g) (fun s => ρ s v)
  have hvb : v ∣ b := by
    have hh := Finset.dvd_prod_of_mem (fun g : G => ρ g v) (Finset.mem_univ 1)
    rw [map_one] at hh
    exact hh
  obtain ⟨c,hc⟩ := hvb
  have ha : ι (u * c) = x * ι b := by
    rw [map_mul, (div_eq_iff hn').mp he, hc, map_mul, mul_assoc]
  refine ⟨u * c,b,hb,?_,hb',(div_eq_iff ((map_ne_zero_iff ι hi).mpr hb)).mpr ha⟩
  intro g
  apply hi
  change algebraMap B (FractionRing B) (ρ g (u * c)) = _
  rw [← lift_algebraMap]
  change lift ρ g (ι (u * c)) = ι (u * c)
  rw [ha, map_mul, (mem_base ρ _).mp hx g]
  unfold ι
  rw [lift_algebraMap, hb']

end Mathieu.LocalTails.FixedLift
