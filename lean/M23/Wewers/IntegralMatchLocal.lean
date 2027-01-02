import M23.Wewers.IntegralMatchComplete
import M23.Wewers.IntegralMatchPointed

/-! Identify two points before completion, using their valuation
rings in the original function fields. The maximal ideal filtration
on the fibre product induces exactly the simultaneous filtrations on
both branches. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open PowerSeries IsLocalRing Infinity
variable {E F k : Type} [Field E] [Field F] [Field k]
    (v : E →+* Fr k) (w : F →+* Fr k)

def valueAt := constantCoeff.comp (localSeries v)

instance valueAt_local : IsLocalHom (valueAt v) where
  map_nonunit x h := by
    by_contra hn
    have hh := (Infinity.mem_maximalIdeal_iff v x).mp
      ((IsLocalRing.mem_maximalIdeal _).mpr hn)
    exact isUnit_iff_ne_zero.mp h (X_dvd_iff.mp hh)

def RationalPoint : Prop := Uniform v ∧ ∀ c : k, ∃ x, v x = inc k (C c)

theorem RationalPoint.surj (h : RationalPoint v) : Function.Surjective (valueAt v) := by
  intro a
  obtain ⟨x,hx⟩ := h.2 a
  let y : valuationSubring v := ⟨x,show integral v x from ⟨_,hx⟩⟩
  have h' : localSeries v y = C a := inc_inj k ((inc_localSeries v y).trans hx)
  exact ⟨y,by rw [valueAt,RingHom.comp_apply,h',constantCoeff_C]⟩

abbrev LocalPair := ↥(RingHom.pullback (valueAt v) (valueAt w))

namespace LocalPair
instance localRing : IsLocalRing (LocalPair v w) := RingHom.isLocalRing_pullback _ _

abbrev L := RingHom.pullbackFst (valueAt v) (valueAt w)
abbrev R := RingHom.pullbackSnd (valueAt v) (valueAt w)

def expand : LocalPair v w →+* Node k :=
  (((localSeries v).comp (L v w)).prod ((localSeries w).comp (R v w))).codRestrict _
    (fun x => x.property)

theorem injective : Function.Injective (expand v w) := by
  intro x y e
  exact Subtype.ext (Prod.ext (localSeries_injective v (congrArg Node.left e))
    (localSeries_injective w (congrArg Node.right e)))

theorem range (x : Node k) :
    x ∈ (expand v w).range ↔ (∃ a, v a = inc k (Node.left x)) ∧
      (∃ b, w b = inc k (Node.right x)) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨_,(inc_localSeries v (L v w y)).symm⟩,⟨_,(inc_localSeries w (R v w y)).symm⟩⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  let u : valuationSubring v := ⟨a,show integral v a from ⟨_,ha⟩⟩
  let t : valuationSubring w := ⟨b,show integral w b from ⟨_,hb⟩⟩
  have hu : localSeries v u = Node.left x := inc_inj k ((inc_localSeries v u).trans ha)
  have ht : localSeries w t = Node.right x := inc_inj k ((inc_localSeries w t).trans hb)
  have he : valueAt v u = valueAt w t := by
    change constantCoeff (localSeries v u) = constantCoeff (localSeries w t)
    rw [hu,ht,Node.residue]
  exact ⟨⟨(u,t),he⟩,Node.ext hu ht⟩

theorem maximal (x : LocalPair v w) :
    x ∈ maximalIdeal (LocalPair v w) ↔ valueAt v (L v w x) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,← isUnit_map_iff ((valueAt v).comp (L v w)),
    isUnit_iff_ne_zero,not_not,RingHom.comp_apply]

theorem powers (hv : RationalPoint v) (hw : RationalPoint w) (n : ℕ) :
    maximalIdeal (LocalPair v w)^n = (Node.origin k ^ n).comap (expand v w) := by
  ext x
  rw [Ideal.mem_comap,Node.origin_power]
  change _ ↔ X^n ∣ localSeries v (L v w x) ∧ X^n ∣ localSeries w (R v w x)
  rw [← mem_maximalIdeal_pow_iff v hv.1,← mem_maximalIdeal_pow_iff w hw.1]
  constructor
  · intro hx
    have proj {A : Type} [CommRing A] [IsLocalRing A] (f : LocalPair v w →+* A)
        [IsLocalHom f] : f x ∈ maximalIdeal A ^ n := by
      have hs : (maximalIdeal _).map f ≤ maximalIdeal A :=
        Ideal.map_le_iff_le_comap.mpr fun _ hb =>
          (IsLocalRing.mem_maximalIdeal _).mpr (fun hu =>
            (IsLocalRing.mem_maximalIdeal _).mp hb (isUnit_of_map_unit f _ hu))
      have hh := Ideal.mem_map_of_mem f hx
      rw [Ideal.map_pow] at hh
      exact (pow_le_pow_left' hs _) hh
    exact ⟨proj _,proj _⟩
  rintro ⟨hl,hr⟩
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨a,ha⟩ := uniformizer_associated v hv.1
  obtain ⟨b,hb⟩ := uniformizer_associated w hw.1
  rw [maximalIdeal_eq_span v a ha,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hl
  rw [maximalIdeal_eq_span w b hb,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hr
  obtain ⟨c,hc⟩ := hl
  obtain ⟨d,hd⟩ := hr
  obtain ⟨u,hu⟩ := RingHom.surjective_pullbackFst_of_surjective (valueAt v) _ (hw.surj w) c
  obtain ⟨z,hz⟩ := RingHom.surjective_pullbackSnd_of_surjective _ (valueAt w) (hv.surj v) d
  have ea : valueAt v a = 0 := X_dvd_iff.mp ha.dvd
  have eb : valueAt w b = 0 := X_dvd_iff.mp hb.dvd
  let l : LocalPair v w := ⟨(a,0),ea.trans (map_zero (valueAt w)).symm⟩
  let r : LocalPair v w := ⟨(0,b),(map_zero (valueAt v)).trans eb.symm⟩
  have eq : x = l^n*u + r^n*z := by
    apply Subtype.ext
    apply Prod.ext
    · change L v w x = L v w (l^n*u + r^n*z)
      rw [map_add,map_mul,map_pow,map_mul,map_pow,show L v w r = 0 from rfl,
        zero_pow hn,zero_mul,add_zero,show L v w u = c from hu]
      exact hc
    · change R v w x = R v w (l^n*u + r^n*z)
      rw [map_add,map_mul,map_pow,map_mul,map_pow,show R v w l = 0 from rfl,
        zero_pow hn,zero_mul,zero_add,show R v w z = d from hz]
      exact hd
  have el := (maximal v w l).mpr ea
  have er := (maximal v w r).mpr (map_zero (valueAt v))
  rw [eq]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow el n))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow er n))

theorem completed (hv : RationalPoint v) (hw : RationalPoint w) :
    ∃ e : AdicCompletion (maximalIdeal (LocalPair v w)) (LocalPair v w) ≃+* Node k,
      ∀ x, e (AdicCompletion.of _ _ x) = expand v w x := by
  have := Node.complete (k := k)
  apply completionEquiv _ _ _ (powers v w hv hw)
  intro y n
  obtain ⟨a,ha⟩ := dense v hv.1 hv.2 (Node.left y) (n+1)
  obtain ⟨b,hb⟩ := dense w hw.1 hw.2 (Node.right y) (n+1)
  have h {x z : PowerSeries k} (he : X^(n+1) ∣ x-z) : constantCoeff x = constantCoeff z := by
    have e := X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans he)
    rwa [map_sub,sub_eq_zero] at e
  have he : valueAt v a = valueAt w b := (h ha).symm.trans ((Node.residue y).trans (h hb))
  refine ⟨⟨(a,b),he⟩,?_⟩
  rw [Node.origin_power,map_sub,map_sub]
  exact ⟨(pow_dvd_pow _ n.le_succ).trans ha,(pow_dvd_pow _ n.le_succ).trans hb⟩

end LocalPair
end Mathieu.LocalTails.Marking
