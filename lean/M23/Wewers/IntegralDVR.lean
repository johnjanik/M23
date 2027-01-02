import M23.Wewers.IntegralDVRRoot
import M23.Wewers.WittBase
import M23.Wewers.CentralWitness
import M23.Wewers.IntegralWild
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! One coefficient ring for the five positions. The primitive roots
of orders 11 and 12 come from the Teichmüller map. The primitive 23rd
root is obtained inside the same ramified ring by Hensel lifting. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open IsLocalRing WittBase

variable (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]

namespace RamifiedBase

/-- The four required powers divide the common ramification index. -/
theorem divides_index {s : ℕ} (hs : s = 7 ∨ s = 8 ∨ s = 14 ∨ s = 15) :
    22 * s ∣ 18480 := by
  rcases hs with rfl|rfl|rfl|rfl <;> decide

abbrev Coeff (k : Type) [Field k] := Ext (23 : W k) 18480

omit [IsAlgClosed k] in
theorem witt_prime : Irreducible (23 : W k) := by
  simpa only [Nat.cast_ofNat] using WittVector.irreducible 23 (k := k)

theorem domain : IsDomain (Coeff k) :=
  AdjoinRoot.isDomain_of_prime (prime_poly (by decide : 0 < 18480) (witt_prime k))

theorem rank : Module.finrank (W k) (Coeff k) = 18480 :=
  finite_degree (by decide : 0 < 18480)

theorem characteristic : CharZero (Coeff k) := by
  have := WittBase.charZero k
  have hinj : Function.Injective (algebraMap (W k) (Coeff k)) :=
    base_injective (by decide : 0 < 18480)
  constructor
  intro m n h
  apply Nat.cast_injective (R := W k)
  apply hinj
  rw [map_natCast,map_natCast,h]

theorem complete_dvr :
    letI : IsDomain (Coeff k) := domain k
    ∃ (_ : IsLocalRing (Coeff k)) (_ : IsDiscreteValuationRing (Coeff k))
      (_ : IsAdicComplete (maximalIdeal (Coeff k)) (Coeff k))
      (_ : CharP (ResidueField (Coeff k)) 23) (_ : IsAlgClosed (ResidueField (Coeff k))),
      maximalIdeal (Coeff k) = Ideal.span {π (23 : W k) 18480} ∧
        Nonempty (ResidueField (Coeff k) ≃+* k) := by
  let : IsDomain (Coeff k) := domain k
  have : IsAdicComplete (Ideal.span {(23 : W k)}) (W k) := by
    rw [← WittBase.ker_eq_span]
    exact WittBase.complete k
  obtain ⟨hl,hd,hπ,hc,⟨e⟩⟩ := dvr (by decide : 0 < 18480) (reduction k)
    (ker_eq_span k) (witt_prime k) (surjective k)
  have hp := CharP.of_ringHom_of_ne_zero e.symm.toRingHom 23 (by decide)
  exact ⟨hl,hd,hc,hp,IsAlgClosed.of_ringEquiv k _ e.symm,hπ,⟨e⟩⟩

theorem tame_root (n : ℕ) (hn : ¬23 ∣ n) :
    ∃ a : Coeff k, IsPrimitiveRoot a n := by
  have : NeZero (n : k) := NeZero.of_not_dvd k hn
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  have hi : Function.Injective (WittVector.teichmuller 23 (R := k)) :=
    Function.LeftInverse.injective (reduce_teichmuller k)
  have hj : Function.Injective (algebraMap (W k) (Coeff k)) :=
    base_injective (by decide : 0 < 18480)
  exact ⟨_,(hz.map_of_injective hi).map_of_injective hj⟩

end RamifiedBase
open RamifiedBase

/-- The four scales are powers of one uniformizer in a single complete DVR.
Its residue field is identified with the prescribed geometric field. -/
theorem integral_dvr :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
      (_ : IsDiscreteValuationRing R) (_ : IsAdicComplete (maximalIdeal R) R)
      (_ : CharP (ResidueField R) 23) (_ : IsAlgClosed (ResidueField R)),
      ∃ π η ζ ξ : R, maximalIdeal R = Ideal.span {π} ∧ π^18480 = -23 ∧
        IsPrimitiveRoot η 11 ∧ 23 ∣ η - 2 ∧ IsPrimitiveRoot ζ 12 ∧ IsPrimitiveRoot ξ 23 ∧
        (∀ h : ℕ, 22*h ∣ 18480 → (π ^ (18480/(22*h))) ^ (22*h) = -23) ∧
        Nonempty (ResidueField R ≃+* k) := by
  let R := Coeff k
  have hd := domain k
  have hz := characteristic k
  obtain ⟨hl,hv,hc,hp,ha,hm,he⟩ := complete_dvr k
  let t : R := π (23 : W k) 18480
  have ht : t^18480 = -23 := by rw [show t = _ from rfl,root_pow,map_ofNat]
  obtain ⟨a,ha'⟩ := tame_root k 11 (by decide)
  obtain ⟨η,hη,h2⟩ := label_root ha'
  obtain ⟨ζ,hζ⟩ := tame_root k 12 (by decide)
  obtain ⟨ξ,hξ⟩ := primitive_wild (t^840) (by rw [← pow_mul]; exact ht)
  refine ⟨R,inferInstance,hd,hz,hl,hv,hc,hp,ha,t,η,ζ,ξ,hm,ht,hη,h2,hζ,hξ,?_,he⟩
  intro h hh
  rw [← pow_mul,Nat.div_mul_cancel hh,ht]

end Mathieu.LocalTails.Central
