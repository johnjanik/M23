import M23.Wewers.GlobalCompletionSplitTower
import M23.Wewers.GlobalCompletionSplitParameter

/-! A literal tensor over the quotient line, using the integral
closure over that line. Equality as subrings in the same generic
field identifies this closure with the intermediate one. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct
variable {A B T S U E L : Type} [CommRing A] [CommRing B] [CommRing T]
  [CommRing S] [CommRing U] [CommRing E] [CommRing L]

def closedRing (h : A →+* E) : Subring E :=
  let := h.toAlgebra
  (integralClosure A E).toSubring

set_option maxHeartbeats 500000 in
theorem split_closure {n : ℕ} (b : A →+* B) (t : A →+* T)
    (g : B →+* E) (h : A →+* E) (hg : g.comp b = h) (hc : closedRing h = closedRing g)
    (x : B) (span : ∀ y : B, ∃ c : Fin n → A, ∑ i, b (c i) * x^i.val = y)
    (s : Fin n → B →+* S) (e : Fin n → T ≃+* S)
    (he : ∀ i a, e i (t a) = s i (b a))
    (sep : ∀ i j, i ≠ j → IsUnit ((e i).symm (s i x) - (e j).symm (s j x)))
    (j : U →+* L) (u : Fin n → S →+* U) (w : Fin n → E →+* L)
    (localEq : ∀ i, let := (s i).toAlgebra; let := g.toAlgebra
                    let D := integralClosure B E
                    ∃ q : S ⊗[B] D ≃+* U, ∀ a z, j (q (a ⊗ₜ[B] z)) = j (u i a) * w i z.val) :
    let := t.toAlgebra
    let := h.toAlgebra
    let C := integralClosure A E
    ∃ q : T ⊗[A] C ≃+* (Fin n → U), ∀ a z i,
      j (q (a ⊗ₜ[A] z) i) = j (u i (e i a)) * w i z.val := by
  let := t.toAlgebra
  let := h.toAlgebra
  let := g.toAlgebra
  let C := integralClosure A E
  let D := integralClosure B E
  let g' := algebraMap B D
  let := (g'.comp b).toAlgebra
  let d : C ≃+* D := RingEquiv.subringCongr hc
  let d' : C ≃ₐ[A] D := { d with
    commutes' := fun a => Subtype.ext (DFunLike.congr_fun hg.symm a) }
  let p := Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := T)) d'
  obtain ⟨q,hq⟩ := split_tower (S := fun _ => S) b t g' x span s e he sep j u
    (fun i => (w i).comp D.val.toRingHom) localEq
  exact ⟨p.toRingEquiv.trans q,fun a z i => hq a (d z) i⟩

end Mathieu.LocalTails.Global
