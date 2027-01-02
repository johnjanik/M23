import M23.Wewers.CentralExample
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
Choose all constants over a single local domain of characteristic zero
with residue characteristic 23. The local domain need not be discrete.
The congruence η ≡ 2 is proved modulo 23 itself, as needed for the
coefficient estimates before rescaling.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open IsLocalRing Polynomial

theorem primitive_specialize {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (φ : R →+* S) {n : ℕ} (hn : 0 < n) [NeZero (n : S)]
    {z : R} (hz : IsPrimitiveRoot z n) : IsPrimitiveRoot (φ z) n := by
  apply isRoot_cyclotomic_iff.mp
  rw [← map_cyclotomic n φ]
  exact (hz.isRoot_cyclotomic hn).map φ

theorem label_root {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CharP (ResidueField R) 23] {e : R} (he : IsPrimitiveRoot e 11) :
    ∃ η : R, IsPrimitiveRoot η 11 ∧ 23 ∣ η - 2 := by
  let k := ResidueField R
  have : NeZero ((11 : ℕ) : k) := NeZero.of_not_dvd k (by decide : ¬23 ∣ 11)
  have he' := primitive_specialize (residue R) (by decide : 0 < 11) he
  obtain ⟨i, _, hi⟩ := he'.eq_pow_of_pow_eq_one (primitive_two (K := k)).pow_eq_one
  let η := e ^ i
  have hη : residue R η = 2 := (map_pow _ _ _).trans hi
  have hpow : η ^ 11 = 1 := by
    unfold η
    rw [← pow_mul, Nat.mul_comm, pow_mul,
      he.pow_eq_one, one_pow]
  refine ⟨η, ⟨hpow,fun m hm => ?_⟩, ?_⟩
  · apply (primitive_two (K := k)).dvd_of_pow_eq_one
    rw [← hη, ← map_pow, hm, map_one]
  let u := ∑ j ∈ Finset.range 11, η ^ j * (2 : R) ^ (11 - 1 - j)
  have hu : IsUnit u := by
    apply (residue_ne_zero_iff_isUnit _).mp
    unfold u
    simp only [map_sum, map_mul, map_pow, hη, map_ofNat, geom_sum₂_self]
    have h2 := (primitive_two (K := k)).ne_zero (by decide)
    exact mul_ne_zero (NeZero.ne _) (pow_ne_zero _ h2)
  rw [← hu.dvd_mul_left, show u * (η - 2) = _ from geom_sum₂_mul η 2 11, hpow]
  exact ⟨-89, by ring⟩

private abbrev A := integralClosure ℤ (AlgebraicClosure ℚ)

private theorem root_in_A (n : ℕ) (hn : 0 < n) :
    ∃ z : A, IsPrimitiveRoot z n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  refine ⟨⟨z,hz.isIntegral hn⟩, ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := A.val) hz Subtype.val_injective

private theorem scale_in_A (h : ℕ) (hh : 0 < h) :
    ∃ lam : A, lam ^ (22 * h) = -23 := by
  have hp : 0 < 22 * h := by omega
  obtain ⟨lam,hl⟩ := IsAlgClosed.exists_pow_nat_eq (-23 : AlgebraicClosure ℚ) hp
  have hint : IsIntegral ℤ lam := by
    apply IsIntegral.of_pow hp
    rw [hl]
    simpa using (isIntegral_intCast (R := ℤ) (B := AlgebraicClosure ℚ) (-23))
  refine ⟨⟨lam,hint⟩, ?_⟩
  apply show Function.Injective A.val from Subtype.val_injective
  rw [map_pow, map_neg, map_ofNat]
  exact hl

private theorem prime_over : ∃ P : Ideal A, P.IsMaximal ∧ (23 : A) ∈ P := by
  let p : Ideal ℤ := Ideal.span {(23 : ℤ)}
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by decide : (23 : ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  have : p.IsMaximal := hp.isMaximal (by unfold p; rw [Ne, Ideal.span_singleton_eq_bot]; decide)
  obtain ⟨P, hP, hlie⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) p
  refine ⟨P, hP, ?_⟩
  have h23 : (23 : ℤ) ∈ p := Ideal.subset_span (by simp)
  rw [(Ideal.liesOver_iff P p).mp hlie, Ideal.mem_under, map_ofNat] at h23
  exact h23

/-- A common mixed-characteristic local domain for all five positions,
the wild roots of unity and every required rescaling. -/
theorem mixed_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
      (_ : CharP (ResidueField R) 23), ∃ η ζ ξ : R,
        IsPrimitiveRoot η 11 ∧ 23 ∣ η - 2 ∧ IsPrimitiveRoot ζ 12 ∧ IsPrimitiveRoot ξ 23 ∧
          ∀ h : ℕ, 0 < h → ∃ lam : R, lam ^ (22 * h) = -23 := by
  obtain ⟨P,hP,h23⟩ := prime_over
  let R := Localization.AtPrime P
  let ι := algebraMap A R
  have inj : Function.Injective ι := IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
  have hc : CharZero R := by
    constructor
    intro m n he
    apply Nat.cast_injective (R := A)
    apply inj
    rw [map_natCast, map_natCast, he]
  have hr : CharP (ResidueField R) 23 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 23)).mpr
    have hh := (IsLocalization.AtPrime.to_map_mem_maximal_iff R P 23).mpr h23
    rw [map_ofNat] at hh
    rw [Nat.cast_ofNat, ← map_ofNat (residue R) 23, residue_eq_zero_iff]
    exact hh
  obtain ⟨e, he⟩ := root_in_A 11 (by decide)
  obtain ⟨η, hη, hd⟩ := label_root (he.map_of_injective inj)
  obtain ⟨ζ, hz⟩ := root_in_A 12 (by decide)
  obtain ⟨ξ, hx⟩ := root_in_A 23 (by decide)
  refine ⟨R, inferInstance, inferInstance, hc, inferInstance, hr, η, ι ζ, ι ξ, hη, hd,
    hz.map_of_injective inj, hx.map_of_injective inj, ?_⟩
  intro h hh
  obtain ⟨lam, hl⟩ := scale_in_A h hh
  refine ⟨ι lam, ?_⟩
  rw [← map_pow, hl, map_neg, map_ofNat]

/-- The reduction from a local domain to its geometric residue field. -/
def residueClosure (R : Type) [CommRing R] [IsLocalRing R] :
    R →+* AlgebraicClosure (ResidueField R) :=
  (algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R))).comp (residue R)

/-- Base change one integral equation to both function fields. -/
def BaseChange {R F : Type} [CommRing R] [Field F] (f : R →+* F)
    (η ζ : R) (a b : F) (j : Position) : Prop :=
  ∃ c : RatFunc F, c ≠ 0 ∧
    ((integralEquation η ζ j).map (Polynomial.mapRingHom f)).map
      (algebraMap F[X] (RatFunc F)) = C c * equation a b j

/-- A single choice of constants and a single integral equation for
each position, with the corresponding generic and residual fields.
This assertion concerns generic points, without a patching assertion. -/
structure GeometricData {R K k : Type} [CommRing R] [Field K] [Field k]
    (ι : R →+* K) (φ : R →+* k) (η ζ ξ : R) : Prop where
  inj : Function.Injective ι
  eta : IsPrimitiveRoot η 11
  label : 23 ∣ η - 2
  zeta : IsPrimitiveRoot ζ 12
  xi : IsPrimitiveRoot ξ 23
  red_eta : φ η = 2
  red_zeta : IsPrimitiveRoot (φ ζ) 12
  /-- Only a finite system of scales can coexist in a DVR. -/
  scales : ∀ h : ℕ, 22*h ∣ 18480 → ∃ lam : R, lam ^ (22 * h) = -23 ∧ φ lam = 0
  generic : ∀ j : Position,
    BaseChange ι η ζ (ι η) (ι ζ) j ∧
    ∃ h : Irreducible (equation (ι η) (ι ζ) j),
      letI : Fact (Irreducible (equation (ι η) (ι ζ) j)) := ⟨h⟩
      IsGalois (quotientBase K) (Cover (ι η) (ι ζ) j) ∧
        Module.finrank (quotientBase K) (Cover (ι η) (ι ζ) j) = 253 ∧
        ∃ σ τ : Cover (ι η) (ι ζ) j ≃ₐ[quotientBase K] Cover (ι η) (ι ζ) j,
          τ * σ = σ * τ ^ multiplier (11 - jump j) ∧ τ * σ ≠ σ * τ
  residual : ∀ j : Position,
    BaseChange φ η ζ 2 (φ ζ) j ∧
    Irreducible (equation 2 (φ ζ) j) ∧
    Module.finrank (RatFunc k) (Cover 2 (φ ζ) j) = 23 ∧
    IsPurelyInseparable (RatFunc k) (Cover 2 (φ ζ) j)

theorem geometric_data {R K k : Type} [CommRing R] [IsDomain R] [Field K] [Field k]
    [CharP k 23] (ι : R →+* K) (φ : R →+* k) (hinj : Function.Injective ι)
    {η ζ ξ : R} (hη : IsPrimitiveRoot η 11) (hd : 23 ∣ η - 2)
    (hz : IsPrimitiveRoot ζ 12) (hx : IsPrimitiveRoot ξ 23)
    (hl : ∀ h : ℕ, 22*h ∣ 18480 → ∃ lam : R, lam ^ (22 * h) = -23) :
    GeometricData ι φ η ζ ξ := by
  have hp : (23 : k) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 23
  have hred := map_dvd φ hd
  rw [map_sub, map_ofNat, map_ofNat, hp, zero_dvd_iff, sub_eq_zero] at hred
  have : NeZero ((12 : ℕ) : k) := NeZero.of_not_dvd k (by decide : ¬23 ∣ 12)
  have hz' := primitive_specialize φ (by decide : 0 < 12) hz
  refine ⟨hinj,hη,hd,hz,hx,hred,hz',?_,?_,?_⟩
  · intro h hh
    obtain ⟨lam,he⟩ := hl h hh
    refine ⟨lam, he, eq_zero_of_pow_eq_zero (n := 22 * h) ?_⟩
    rw [← map_pow, he, map_neg, map_ofNat, hp, neg_zero]
  · intro j
    have ha := hη.map_of_injective hinj
    have hb := hz.map_of_injective hinj
    refine ⟨?_,equation_irreducible ha hb j,generic_cover j ha hb (hx.map_of_injective hinj)⟩
    unfold BaseChange
    rw [integralEquation_map]
    exact generic_equation _ _ _
  · intro j
    refine ⟨?_,equation_irreducible primitive_two hz' j,degree _ _ _,purely_inseparable hz' j⟩
    unfold BaseChange
    rw [integralEquation_map, hred]
    exact generic_equation _ _ _

theorem geometric_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
      (_ : CharP (ResidueField R) 23), ∃ η ζ ξ : R,
        GeometricData (algebraMap R (FractionRing R)) (residueClosure R) η ζ ξ := by
  obtain ⟨R,inst,hd,hc,hl,hr,η,ζ,ξ,hη,he,hz,hx,hs⟩ := mixed_witness
  exact ⟨R,inst,hd,hc,hl,hr,η,ζ,ξ,
    geometric_data _ _ (IsFractionRing.injective R (FractionRing R)) hη he hz hx (fun h hh =>
      hs h (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hh (by decide))))⟩

end Mathieu.LocalTails.Central
