import M23.Wewers.GlobalFiniteJets
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! For two sheets a,b over the same nonzero function T = D² U,
the mixed quotient T/(D_a D_b) is integral since its square is
U_a U_b. A pair of distinct sheets with the same reduction has
opposite signs in the critical parameter. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
open Polynomial
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {i : Tail} {t : B}

/-- Sheets with integral coordinates in the normalization. -/
abbrev Sheet (i : Tail) (k : Type) [Field k] {B : Type} [CommRing B] [Algebra k B] (t : B) :=
  {f : i.Source k →ₐ[k] B // f (i.target k) = t}

def d (s : Sheet i k t) := s.val (i.D k)
def u (s : Sheet i k t) := s.val (i.remaining k)

theorem product (s : Sheet i k t) : d s ^ 2 * u s = t := by
  unfold d u; rw [← map_pow,← map_mul,← factor,s.property]

variable [IsDomain B] [IsIntegrallyClosed B] (ht : t ≠ 0)
include ht

omit [IsDomain B] [IsIntegrallyClosed B] in
theorem dn (s : Sheet i k t) : d s ≠ 0 := by
  intro h
  exact ht ((product s).symm.trans (by rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul]))

private theorem mixed (s r : Sheet i k t) : ∃ b : B, b * d s = d r * u r := by
  let j := algebraMap B (FractionRing B)
  have inj := IsFractionRing.injective B (FractionRing B)
  have hn : j (d s) ≠ 0 := (map_ne_zero_iff _ inj).mpr (dn ht s)
  have he : (j (d r * u r) / j (d s))^2 = j (u s * u r) := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn),← map_pow,← map_pow,← map_mul]
    apply congrArg j
    rw [mul_pow,pow_two (u r),← mul_assoc,product]
    rw [mul_comm _ (d s ^ 2),← mul_assoc,product]
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.of_pow (by decide : 0 < 2) (show IsIntegral B ((j (d r * u r) / j (d s))^2)
      from he.symm ▸ isIntegral_algebraMap))
  exact ⟨b,inj (by rw [map_mul,hb]; exact div_mul_cancel₀ _ hn)⟩

def sign (ht : t ≠ 0) (s r : Sheet i k t) : B := (mixed ht s r).choose

theorem sign_mul (s r : Sheet i k t) : sign ht s r * d s = d r * u r :=
  (mixed ht s r).choose_spec

theorem sign_mul' (s r : Sheet i k t) : sign ht s r * d s * d r = t := by
  rw [sign_mul,mul_right_comm,← sq,product]

theorem sign_flip (s r : Sheet i k t) : sign ht s r = sign ht r s := by
  apply mul_right_cancel₀ (dn ht s)
  apply mul_right_cancel₀ (dn ht r)
  rw [sign_mul',mul_right_comm,sign_mul']

theorem diag (s : Sheet i k t) : sign ht s s = u s := by
  apply mul_right_cancel₀ (dn ht s)
  rw [sign_mul,mul_comm]

theorem triangle (a b c : Sheet i k t) :
    sign ht a b * sign ht b c = u b * sign ht a c := by
  apply mul_right_cancel₀ (dn ht a)
  rw [mul_right_comm,sign_mul,mul_comm (d b),mul_assoc, mul_comm (d b),
    sign_mul, mul_assoc,sign_mul]

variable [CharP k 23] (q : Ideal B) [q.IsMaximal]
local notation "ρ" => Ideal.Quotient.mk q

omit ht [IsDomain B] [IsIntegrallyClosed B] [q.IsMaximal] in
theorem units (s : Sheet i k t) (hs : d s ∈ q) :
    IsUnit (2 : B ⧸ q) ∧ IsUnit (ρ (u s)) := by
  have h := i.tame_at k (nil23 k) ((Ideal.Quotient.mk q).comp s.val.toRingHom)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hs)
  exact ⟨h.1,h.2.2.1⟩

variable [IsNoetherianRing B]

theorem opposite (s r : Sheet i k t)
    (he : ∀ x, ρ (s.val x) = ρ (r.val x)) (hne : s ≠ r) :
    d s ∈ q ∧ ρ (sign ht s r) = -ρ (u s) := by
  let := Ideal.Quotient.field q
  have step (hc : d s ∈ q → ρ (sign ht s r) ≠ -ρ (u s)) : False := by
    apply hne
    apply Subtype.ext
    refine equal q _ _ (fun x => Ideal.Quotient.eq.mp (he x)) (s.property.trans r.property.symm)
      (fun hs => ⟨sign ht s r,sign_mul ht s r,?_,?_⟩)
    · rw [sign_flip];exact sign_mul ht r s
    · rw [map_add,isUnit_iff_ne_zero,← he (i.remaining k)]
      exact fun e => hc hs (eq_neg_of_add_eq_zero_left e)
  exact ⟨by by_contra h;exact step fun hs => False.elim (h hs),
    by by_contra h;exact step fun _ => h⟩

end Mathieu.LocalTails.Tail.FinitePlace
