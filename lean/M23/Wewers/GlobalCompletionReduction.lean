import M23.Wewers.IntegralCentralFibre
import M23.Wewers.CentralGalois

/-! The reduced deck transformations in the normalized coordinate z.
Frobenius is injective, so the horizontal multiplier on a = z^23
determines the multiplier on z itself. An automorphism over a fixes z
and is the identity on the reduced central field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {k : Type} [Field k] [CharP k 23] {ζ : k}
local notation "F" => RatFunc k
local notation "z" => (RatFunc.X : RatFunc k)

theorem vertical_root {ξ : k} (hξ : ξ^23 = 1) : ξ = 1 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact frobenius_inj k 23 (by rw [frobenius_def,hξ,map_one])

private theorem horizontal_z (α : F ≃ₐ[k] F)
    (h : α (z^23) = RatFunc.C 2 * z^23) : α z = RatFunc.C 2 * z := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply frobenius_inj F 23
  have hc : frobenius F 23 (RatFunc.C 2) = RatFunc.C 2 := by simp only [map_ofNat]
  rw [map_mul,hc,frobenius_def,← map_pow,h,frobenius_def]

private theorem fixed_z (α : F ≃ₐ[k] F)
    (h : α (z^23) = z^23) (x : F) : α x = x := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hx : α z = z := frobenius_inj F 23 (by rw [frobenius_def,← map_pow,h,frobenius_def])
  let j := algebraMap k[X] F
  have he : α.toRingEquiv.toRingHom.comp j = j := by
    apply Polynomial.ringHom_ext
    · intro u
      change α (algebraMap k[X] F (C u)) = algebraMap k[X] F (C u)
      rw [RatFunc.algebraMap_C]
      exact α.commutes u
    · change α (algebraMap k[X] F X) = algebraMap k[X] F X
      rw [RatFunc.algebraMap_X,hx]
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective k[X] x
  rw [map_div₀]
  exact congrArg₂ (· / ·) (DFunLike.congr_fun he p) (DFunLike.congr_fun he q)

set_option maxHeartbeats 500000 in
theorem reduced_action (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    let E := Cover 2 ζ j
    let p := equation 2 ζ j
    let a := AdjoinRoot.of p RatFunc.X
    let y := AdjoinRoot.root p
    let d := 11-jump j
    ∃ (e : E ≃ₐ[k] F) (σ : E ≃ₐ[quotientBase k] E) (α : F ≃ₐ[k] F),
      e a = z^23 ∧ e y = reducedY ζ j ∧ e (a^11) = z^253 ∧
      σ a = AdjoinRoot.of p (RatFunc.C 2) * a ∧
      σ y = y ^ multiplier d * AdjoinRoot.of p
        (correction d (RatFunc.C 2) (RatFunc.C (location ζ (flip j))) z) ∧
      (∀ x, α (e x) = e (σ x)) ∧ α z = RatFunc.C 2 * z ∧
      α (reducedY ζ j) = reducedY ζ j ^ multiplier d *
        correction d (RatFunc.C 2) (RatFunc.C (location ζ (flip j))) (z^23) ∧
      ∀ τ : E ≃ₐ[quotientBase k] E, τ a = a → τ = 1 := by
  intro E p a y d
  have : Fact (Irreducible p) := ⟨equation_irreducible primitive_two hz j⟩
  obtain ⟨e,ha,hy,ht,_⟩ := reduced_central_map hz j
  obtain ⟨σ,hσ,_,_,hs⟩ := horizontal (ζ := ζ) j primitive_two
  let α := e.symm.trans ((σ.restrictScalars k).trans e)
  have comm (x : E) : α (e x) = e (σ x) := by
    change e (σ (e.symm (e x))) = _
    rw [AlgEquiv.symm_apply_apply]
  have hc (u : k) : e (AdjoinRoot.of (equation 2 ζ j) (RatFunc.C u)) = RatFunc.C u := e.commutes u
  refine ⟨e,σ,α,ha,hy,?_,hσ,hs,comm,?_,?_,?_⟩
  · rw [map_pow,ha,← pow_mul]
  · apply horizontal_z
    rw [← ha,comm,hσ,map_mul,hc]
  · rw [← hy,comm,hs,map_mul,map_pow]
    simp only [correction,term,map_inv₀,map_prod,map_pow,map_div₀,map_sub,map_mul,hc,ha,d]
  · intro τ hτ
    let β := e.symm.trans ((τ.restrictScalars k).trans e)
    have comm' (x : E) : β (e x) = e (τ x) := by
      change e (τ (e.symm (e x))) = _
      rw [AlgEquiv.symm_apply_apply]
    have hβ : β (z^23) = z^23 := by
      change e a = z ^ 23 at ha
      rw [← ha,comm',hτ]
    exact AlgEquiv.ext fun x => e.injective ((comm' x).symm.trans (fixed_z β hβ (e x)))

end Mathieu.LocalTails.Central
