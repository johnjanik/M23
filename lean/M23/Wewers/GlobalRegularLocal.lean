import M23.Wewers.GlobalStalkFibre
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! Regularity at closed points of a reduced union. A projection to
one component computes the stalk wherever a function supported on that
component is a unit. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
variable {A B : Type} [CommRing A] [CommRing B]

def DiscreteStalk (J : Ideal A) [J.IsPrime] : Prop :=
  ∃ _ : IsDomain (Localization.AtPrime J), IsDiscreteValuationRing (Localization.AtPrime J)

def RegularClosed (A : Type) [CommRing A] : Prop :=
  ∀ (J : Ideal A) [J.IsMaximal], DiscreteStalk J

theorem regular_dedekind [IsDedekindDomain A] (h : ¬IsField A) : RegularClosed A := by
  intro J hJ
  exact ⟨inferInstance,IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    A (Ring.ne_bot_of_isMaximal_of_not_isField hJ h) _⟩

theorem regular_away (f : A →+* B) (hf : Function.Surjective f)
    (hr : RegularClosed B) (J : Ideal A) [hJ : J.IsMaximal]
    {d : A} (hd : d ∉ J) (hk : ∀ x y, f x = f y → d*x = d*y) : DiscreteStalk J := by
  have h : RingHom.ker f ≤ J := by
    intro x hx
    have e := hk x 0 ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
    rw [mul_zero] at e
    exact (hJ.isPrime.mem_or_mem (show d*x ∈ J by rw [e];exact J.zero_mem)).resolve_left hd
  let I := J.map f
  have hI : I.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hf h
  have e : I.comap f = J := (Ideal.comap_map_of_surjective' f hf J).trans (sup_eq_left.mpr h)
  have ec (x : A) : f x ∈ I.primeCompl ↔ x ∈ J.primeCompl := by
    rw [Ideal.mem_primeCompl_iff,Ideal.mem_primeCompl_iff,← e,Ideal.mem_comap]
  let T := Localization.AtPrime I
  let g := (algebraMap B T).comp f
  let := g.toAlgebra
  have : IsLocalization.AtPrime T J := by
    refine ⟨⟨fun y => (IsLocalization.AtPrime.isUnit_to_map_iff T I _).mpr
      ((ec _).mpr y.property),fun z => ?_,?_⟩⟩
    · obtain ⟨⟨b,s⟩,hb⟩ := IsLocalization.surj I.primeCompl z
      obtain ⟨x,hx⟩ := hf b
      obtain ⟨t,ht⟩ := hf s.val
      refine ⟨(x,⟨t,(ec _).mp (ht.symm ▸ s.property)⟩),?_⟩
      change z * algebraMap B T (f t) = algebraMap B T (f x)
      rw [ht,hx]
      exact hb
    · intro x y he
      obtain ⟨⟨s,hs⟩,he'⟩ := (IsLocalization.eq_iff_exists I.primeCompl T
        (x:=f x) (y:=f y)).mp he
      obtain ⟨u,rfl⟩ := hf s
      have eu : u ∈ J.primeCompl := (ec _).mp hs
      have ed : d ∈ J.primeCompl := hd
      refine ⟨⟨d*u,J.primeCompl.mul_mem ed eu⟩,?_⟩
      change d*u*x = d*u*y
      rw [mul_assoc,mul_assoc]
      apply hk
      rw [map_mul,map_mul]
      exact he'
  let w := (IsLocalization.algEquiv J.primeCompl (Localization.AtPrime J) T).toRingEquiv
  obtain ⟨hD,hV⟩ := hr I
  have hD' := Function.Injective.isDomain w w.injective
  exact ⟨hD',IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing w.symm⟩

end Mathieu.LocalTails.Marking
