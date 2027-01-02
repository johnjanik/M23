import M23.Wewers.Patch
import M23.BoundaryLifting

/-!
The componentwise group action on compatible pairs. An equivariant
identification of closed boundaries suffices when the two overlap algebras
are complete and formally étale over the overlap base.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.Pairs

variable {R A C W : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
  [Algebra R A] [Algebra R C] [Algebra R W] {G : Type*} [Group G]

section
variable (f : A →ₐ[R] W) (g : C →ₐ[R] W)
  (α : G →* (A ≃ₐ[R] A)) (γ : G →* (C ≃ₐ[R] C))
  (agree : ∀ s a c, f a = g c → f (α s a) = g (γ s c))

private def component (s : G) : Pairs f g →ₐ[R] Pairs f g :=
  (((α s).toAlgHom.comp (left f g)).prod ((γ s).toAlgHom.comp (right f g))).codRestrict
    (f.pullback g) (fun b => agree s _ _ (match_on_overlap f g b))

private theorem cancel (s u : G) (h : s * u = 1) :
    (component f g α γ agree s).comp (component f g α γ agree u) =
    AlgHom.id R (Pairs f g) := by
  apply AlgHom.ext
  intro b
  apply ext f g
  · change α s (α u (left f g b)) = left f g b
    rw [← AlgEquiv.mul_apply, ← map_mul, h, map_one, AlgEquiv.one_apply]
  · change γ s (γ u (right f g b)) = right f g b
    rw [← AlgEquiv.mul_apply, ← map_mul, h, map_one, AlgEquiv.one_apply]

/-- Descend the local actions. The inverse on a pair is the action of the
inverse group element, so no extra compatibility for inverses is required. -/
def action : G →* (Pairs f g ≃ₐ[R] Pairs f g) where
  toFun s := AlgEquiv.ofAlgHom
    (component f g α γ agree s) (component f g α γ agree s⁻¹)
    (cancel f g α γ agree _ _ (mul_inv_cancel s))
    (cancel f g α γ agree _ _ (inv_mul_cancel s))
  map_one' := by
    apply AlgEquiv.ext
    intro b
    apply ext f g
    · change α 1 (left f g b) = left f g b
      rw [map_one, AlgEquiv.one_apply]
    · change γ 1 (right f g b) = right f g b
      rw [map_one, AlgEquiv.one_apply]
  map_mul' s u := by
    apply AlgEquiv.ext
    intro b
    apply ext f g
    · change α (s * u) (left f g b) = α s (α u (left f g b))
      rw [map_mul, AlgEquiv.mul_apply]
    · change γ (s * u) (right f g b) = γ s (γ u (right f g b))
      rw [map_mul, AlgEquiv.mul_apply]

@[simp] theorem left_action (s : G) (b : Pairs f g) :
    left f g (action f g α γ agree s b) = α s (left f g b) := rfl

@[simp] theorem right_action (s : G) (b : Pairs f g) :
    right f g (action f g α γ agree s b) = γ s (right f g b) := rfl

include agree in
theorem action_unique :
    ∃! ρ : G →* (Pairs f g ≃ₐ[R] Pairs f g), ∀ s b,
      left f g (ρ s b) = α s (left f g b) ∧ right f g (ρ s b) = γ s (right f g b) := by
  refine ⟨action f g α γ agree, fun _ _ => ⟨rfl,rfl⟩, ?_⟩
  intro ρ h
  exact MonoidHom.ext fun s => AlgEquiv.ext fun b => ext f g (h s b).1 (h s b).2

/-- Faithfulness on the open chart survives gluing. Clear denominators
to test the two automorphisms on any prescribed open section. -/
theorem faithful_action (t : R) (hu : IsUnit (algebraMap R A t))
    (clear : ∀ w : W, ∃ n : ℕ, ∃ c, w * algebraMap R W t ^ n = g c)
    (faithful : Function.Injective α) : Function.Injective (action f g α γ agree) := by
  intro s u h
  apply faithful
  apply AlgEquiv.ext
  intro a
  obtain ⟨n,c,hc⟩ := clear (f a)
  have eq : f (a * algebraMap R A t ^ n) = g c := by
    rw [map_mul, map_pow, f.commutes, hc]
  let b : Pairs f g := ⟨(a * algebraMap R A t ^ n,c),eq⟩
  have same : α s (left f g b) = α u (left f g b) := by
    rw [← left_action f g α γ agree, h, left_action]
  change α s (a * algebraMap R A t ^ n) = α u (a * algebraMap R A t ^ n) at same
  rw [map_mul, map_mul, map_pow, map_pow, AlgEquiv.commutes, AlgEquiv.commutes] at same
  exact (hu.pow n).mul_right_cancel same
end

section
variable {S B : Type} [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [Algebra S W]
  [IsScalarTower R S B] [IsScalarTower R S W]
  [Algebra.FormallyEtale S B] [Algebra.FormallyEtale S W]

/-- First lift an equivariant closed boundary identification, then glue the
actions. The overlap base S can differ from the ground ring R of the pieces. -/
theorem boundary_action (I : Ideal B) (J : Ideal W)
    [IsAdicComplete I B] [IsAdicComplete J W] (e : (B ⧸ I) ≃ₐ[S] (W ⧸ J))
    (f : A →ₐ[R] W) (l : C →ₐ[R] B)
    (α : G →* (A ≃ₐ[R] A)) (γ : G →* (C ≃ₐ[R] C))
    (β : G →* (B ≃ₐ[S] B)) (ω : G →* (W ≃ₐ[S] W))
    (hf : ∀ s a, f (α s a) = ω s (f a))
    (hl : ∀ s c, l (γ s c) = β s (l c))
    (closed : ∀ s b w, e (Ideal.Quotient.mk I b) = Ideal.Quotient.mk J w →
      e (Ideal.Quotient.mk I (β s b)) = Ideal.Quotient.mk J (ω s w)) :
    ∃! u : B ≃ₐ[S] W, (∀ b, Ideal.Quotient.mk J (u b) = e (Ideal.Quotient.mk I b)) ∧
      (∀ s b, u (β s b) = ω s (u b)) ∧
      let g := (u.restrictScalars R).toAlgHom.comp l
      ∃! ρ : G →* (Pairs f g ≃ₐ[R] Pairs f g), ∀ s x,
        left f g (ρ s x) = α s (left f g x) ∧ right f g (ρ s x) = γ s (right f g x) := by
  obtain ⟨u, hu, unique⟩ := boundary_lift I J e
  have comm (s) (b) : u (β s b) = ω s (u b) :=
    boundary_commutes J u (β s) (ω s)
      (fun x => (hu _).trans (closed s x (u x) (hu x).symm)) b
  let g := (u.restrictScalars R).toAlgHom.comp l
  refine ⟨u, ⟨hu, comm, action_unique f g α γ ?_⟩, fun v hv => unique v hv.1⟩
  intro s a c h
  change f a = u (l c) at h
  change f (α s a) = u (l (γ s c))
  rw [hf, hl, comm, h]
end
end Mathieu.LocalTails.Affine.Pairs
