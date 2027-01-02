import M23.Wewers.GlobalCompletionTransferBase

/-! A compatible deck transformation and base change transport a
completed normalization uniquely. Compatibility holds on the
entire generic field, including rational functions with poles. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T'']
  [IsDomain T] [IsDomain T'] [IsDomain T'']
local notation "L" => FractionRing T
local notation "L'" => FractionRing T'
local notation "j" => algebraMap T (FractionRing T)
local notation "j'" => algebraMap T' (FractionRing T')

def fraction (e : T ≃+* T') : L ≃+* L' :=
  IsFractionRing.ringEquivOfRingEquiv e

omit [IsDomain T] [IsDomain T'] in
theorem fraction_apply (e : T ≃+* T') (t : T) : fraction e (j t) = j' (e t) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap e t

theorem fraction_refl (z : L) : fraction (RingEquiv.refl T) z = z := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective T z
  rw [map_div₀,fraction_apply,fraction_apply]
  rfl

theorem fraction_trans (e : T ≃+* T') (e' : T' ≃+* T'') (z : L) :
    fraction (e.trans e') z = fraction e' (fraction e z) := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective T z
  simp only [map_div₀,fraction_apply,RingEquiv.trans_apply]

variable {A B S S' E : Type} [CommRing A] [Field B] [CommRing S] [CommRing S']
  [Field E] [Algebra B E] [IsDomain A] [FiniteDimensional B E]
  {α : A →+* B} {f : A →+* S} {f' : A →+* S'}
  {g : S →+* T} {g' : S' →+* T'}

set_option maxHeartbeats 500000 in
theorem Compared.transfer {ι : E →+* FractionRing T} {ι' : E →+* FractionRing T'}
    (h : Compared (E := E) α f g ι) (h' : Compared (E := E) α f' g' ι')
    (hα : let := α.toAlgebra; IsFractionRing A B)
    (a : A ≃+* A) (s : S ≃+* S') (δ : E ≃+* E)
    (hs : ∀ x, s (f x) = f' (a x))
    (hδ : ∀ x, δ (algebraMap B E (α x)) = algebraMap B E (α (a x))) :
    ∃! e : T ≃+* T', (∀ y, e (g y) = g' (s y)) ∧
      ∀ z : E, fraction e (ι z) = ι' (δ z) := by
  let := α.toAlgebra
  let := f.toAlgebra
  let := f'.toAlgebra
  let := g.toAlgebra
  let := g'.toAlgebra
  let := ((algebraMap B E).comp α).toAlgebra
  have : IsFractionRing A B := hα
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  let D := integralClosure A E
  have : IsFractionRing D E := integralClosure.isFractionRing_of_finite_extension B E
  obtain ⟨p,hp⟩ := h
  obtain ⟨p',hp'⟩ := h'
  obtain ⟨d,hd,hda⟩ := closure_transport (A := A) a δ hδ
  obtain ⟨q,hq⟩ := tensor_transport a s d hs hda
  let e := (p.symm.toRingEquiv.trans q).trans p'.toRingEquiv
  have he (x : S) (z : D) : e (p (x ⊗ₜ[A] z)) = p' (s x ⊗ₜ[A] d z) := by
    change p' (q (p.symm (p _))) = _
    rw [AlgEquiv.symm_apply_apply,hq]
  have he₁ (x : S) : e (g x) = g' (s x) := by
    have eq : g x = p (x ⊗ₜ[A] (1 : D)) := by
      apply IsFractionRing.injective T L
      rw [hp]
      change _ = j (g x) * ι 1
      rw [map_one,mul_one]
    rw [eq,he,map_one]
    apply IsFractionRing.injective T' L'
    rw [hp']
    change _ * ι' 1 = _
    rw [map_one,mul_one]
  have he₂ (z : D) : fraction e (ι z.val) = ι' (δ z.val) := by
    have eq : ι z.val = j (p (1 ⊗ₜ[A] z)) := by
      rw [hp,map_one,map_one,one_mul]
    rw [eq,fraction_apply,he,hp',hd,map_one,map_one,map_one,one_mul]
  refine ⟨e,⟨he₁,?_⟩,?_⟩
  · intro z
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective D z
    change fraction e (ι (x.val / y.val)) = ι' (δ (x.val / y.val))
    rw [map_div₀,map_div₀,he₂,he₂,map_div₀,map_div₀]
  · rintro r ⟨hr,hr'⟩
    apply RingEquiv.ext
    intro t
    obtain ⟨v,rfl⟩ := p.surjective t
    induction v using TensorProduct.inductionOn with
    | add _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
    | tmul x z =>
      apply IsFractionRing.injective T' L'
      rw [← fraction_apply,← fraction_apply,hp,map_mul,map_mul,fraction_apply,
        fraction_apply,hr,hr',he₁,he₂]

end Mathieu.LocalTails.Global
