import M23.Wewers.WittAction
import M23.Wewers.FixedLift

/-!
Identify the fixed field of the lifted Witt action. The extension is
over the field of fractions of the Witt vectors of the perfect closure
of the original base. Descent to the original parameter field would
require a further argument.
-/

set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.WittFixed
open WittBase

variable (F E : Type) [Field F] [Field E] [Algebra F E] [CharP F 23] [CharP E 23]
local notation "K" => PerfectClosure F 23
local notation "L" => PerfectClosure E 23
local notation "A" => W K
local notation "B" => W L
local notation "ι" => PerfectClosure.of E 23

def perfectMap : K →+* L :=
  PerfectClosure.lift F 23 L ((ι).comp (algebraMap F E))

theorem perfectMap_of (a : F) :
    perfectMap F E (PerfectClosure.of F 23 a) = ι (algebraMap F E a) := rfl

def wittMap : A →+* B := WittVector.map (perfectMap F E)

theorem wittMap_injective : Function.Injective (wittMap F E) :=
  WittVector.map_injective _ (perfectMap F E).injective

def fracMap : FractionRing A →+* FractionRing B :=
  IsFractionRing.lift (g := (algebraMap B (FractionRing B)).comp (wittMap F E))
    ((IsFractionRing.injective B _).comp (wittMap_injective F E))

theorem fracMap_algebraMap (a : A) :
    fracMap F E (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (wittMap F E a) :=
  IsFractionRing.lift_algebraMap _ a

theorem extend_perfectMap (σ : E ≃ₐ[F] E) (x : K) :
    WittAction.extend F E σ (perfectMap F E x) = perfectMap F E x := by
  obtain ⟨⟨n,a⟩,rfl⟩ := PerfectClosure.mk_surjective F 23 x
  apply (injective_frobenius L 23).iterate n
  rw [← RingHom.map_iterate_frobenius, ← RingHom.map_iterate_frobenius,
    PerfectClosure.iterate_frobenius_mk, perfectMap_of, WittAction.extend_of, σ.commutes]

theorem lift_wittMap (σ : E ≃ₐ[F] E) (a : A) :
    WittAction.lift F E σ (wittMap F E a) = wittMap F E a := by
  apply WittVector.ext
  intro n
  rw [WittAction.lift_coeff, wittMap, WittVector.map_coeff, extend_perfectMap]

variable [FiniteDimensional F E] [IsGalois F E]

theorem perfect_fixed (x : L) :
    (∀ σ, WittAction.extend F E σ x = x) ↔ ∃ y : K, perfectMap F E y = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨n,a⟩,rfl⟩ := PerfectClosure.mk_surjective E 23 x
    have ha : a ∈ Set.range (algebraMap F E) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed a).mpr
      intro σ
      apply (ι).injective
      rw [← WittAction.extend_of F E σ a, ← PerfectClosure.iterate_frobenius_mk E 23 n a,
        RingHom.map_iterate_frobenius, h σ]
    obtain ⟨b,rfl⟩ := ha
    refine ⟨PerfectClosure.mk F 23 (n,b), ?_⟩
    apply (injective_frobenius L 23).iterate n
    rw [← RingHom.map_iterate_frobenius, PerfectClosure.iterate_frobenius_mk,
      PerfectClosure.iterate_frobenius_mk, perfectMap_of]
  · rintro ⟨y,rfl⟩ σ
    exact extend_perfectMap F E σ y

theorem witt_fixed (w : B) :
    (∀ σ, WittAction.lift F E σ w = w) ↔ ∃ a : A, wittMap F E a = w := by
  refine ⟨fun h => ?_, ?_⟩
  · have hc (n : ℕ) := (perfect_fixed F E (w.coeff n)).mp (fun σ => by
      rw [← WittAction.lift_coeff F E σ w n, h σ])
    choose a ha using hc
    exact ⟨WittVector.mk 23 a, WittVector.ext ha⟩
  · rintro ⟨a,rfl⟩ σ
    exact lift_wittMap F E σ a

/-- The fixed field is the image of Frac(W(F^perf)). -/
theorem base_eq_fieldRange :
    FixedLift.base (WittAction.lift F E) = (fracMap F E).fieldRange := by
  apply Subfield.ext
  intro x
  rw [RingHom.mem_fieldRange]
  constructor
  · intro hx
    obtain ⟨a,b,_,ha,hb,e⟩ := FixedLift.invariant_fraction _ hx
    obtain ⟨c,rfl⟩ := (witt_fixed F E a).mp ha
    obtain ⟨d,rfl⟩ := (witt_fixed F E b).mp hb
    refine ⟨algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) d, ?_⟩
    rw [map_div₀, fracMap_algebraMap, fracMap_algebraMap, e]
  · rintro ⟨y,rfl⟩
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A y
    rw [map_div₀, fracMap_algebraMap, fracMap_algebraMap, FixedLift.mem_base]
    intro σ
    rw [map_div₀, FixedLift.lift_algebraMap, FixedLift.lift_algebraMap,
      lift_wittMap, lift_wittMap]

end Mathieu.LocalTails.WittFixed
