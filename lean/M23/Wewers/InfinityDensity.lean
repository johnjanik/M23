import M23.Wewers.InfinityTangent
import Mathlib.RingTheory.Valuation.RamificationGroup

/-! The valuation ring cut out by the Laurent expansion in the original field.
The expansion reflects divisibility. An order-one element gives a discrete
valuation ring, and constants give approximation to arbitrary order. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries IsLocalRing

variable {k E : Type} [Field k] [Field E] (v : E →+* Fr k)

theorem integral_or_inverse (x : E) : integral v x ∨ integral v x⁻¹ := by
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries k) (v x) with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact Or.inl ⟨a,ha.symm⟩
  · exact Or.inr ⟨a,(map_inv₀ v x).trans ha.symm⟩

def valuationSubring : ValuationSubring E where
  carrier := {x | integral v x}
  zero_mem' := ⟨0, by rw [map_zero,map_zero]⟩
  one_mem' := ⟨1, by rw [map_one,map_one]⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨-a,by rw [map_neg,ha,map_neg]⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,by rw [map_mul,ha,hb,map_mul]⟩
  mem_or_inv_mem' := integral_or_inverse v

theorem mem_valuationSubring (x : E) : x ∈ valuationSubring v ↔ integral v x := Iff.rfl

private def liftSeries (x : valuationSubring v) : PowerSeries k :=
  ((mem_valuationSubring v x).mp x.prop).choose

private theorem liftSeries_eq (x : valuationSubring v) : inc k (liftSeries v x) = v x :=
  ((mem_valuationSubring v x).mp x.prop).choose_spec.symm

def localSeries : valuationSubring v →+* PowerSeries k where
  toFun := liftSeries v
  map_one' := inc_inj k (by rw [liftSeries_eq,map_one]; exact map_one v)
  map_zero' := inc_inj k (by rw [liftSeries_eq,map_zero]; exact map_zero v)
  map_add' x y := inc_inj k (by rw [map_add,liftSeries_eq,liftSeries_eq,liftSeries_eq];
                                 exact map_add v _ _)
  map_mul' x y := inc_inj k (by rw [map_mul,liftSeries_eq,liftSeries_eq,liftSeries_eq];
                                 exact map_mul v _ _)

theorem inc_localSeries (x : valuationSubring v) : inc k (localSeries v x) = v x :=
  liftSeries_eq v x

theorem localSeries_injective : Function.Injective (localSeries v) := by
  intro x y h
  apply Subtype.ext
  apply v.injective
  rw [← inc_localSeries,← inc_localSeries,h]

theorem localSeries_dvd_iff (x y : valuationSubring v) :
    localSeries v x ∣ localSeries v y ↔ x ∣ y := by
  refine ⟨?_,fun h => map_dvd (localSeries v) h⟩
  rintro ⟨b,hb⟩
  by_cases hx : x = 0
  · rw [hx,map_zero,zero_mul] at hb
    rw [localSeries_injective v (hb.trans (map_zero _).symm)]
    exact dvd_zero _
  have hn : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  have hm : integral v ((y : E) / x) := by
    refine ⟨b,?_⟩
    rw [map_div₀,div_eq_iff ((map_ne_zero v).mpr hn),
      ← inc_localSeries,← inc_localSeries,hb,map_mul,mul_comm]
  exact ⟨⟨_,hm⟩,Subtype.ext (mul_div_cancel₀ _ hn).symm⟩

theorem mem_maximalIdeal_iff (x : valuationSubring v) :
    x ∈ maximalIdeal (valuationSubring v) ↔ X ∣ localSeries v x := by
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_dvd_one,
    ← localSeries_dvd_iff,map_one,← isUnit_iff_dvd_one,isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero,not_not,X_dvd_iff]

theorem uniformizer_associated (hu : Uniform v) :
    ∃ π : valuationSubring v, Associated (X : PowerSeries k) (localSeries v π) := by
  obtain ⟨x,a,hx,ha⟩ := hu
  let π : valuationSubring v := ⟨x,show integral v x from ⟨_,hx⟩⟩
  have h := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)
  refine ⟨π,h.unit,?_⟩
  rw [h.unit_spec]
  exact inc_inj k (hx.symm.trans (inc_localSeries v π).symm)

theorem maximalIdeal_eq_span (π : valuationSubring v)
    (hπ : Associated (X : PowerSeries k) (localSeries v π)) :
    maximalIdeal (valuationSubring v) = Ideal.span {π} := by
  ext x
  rw [mem_maximalIdeal_iff,Ideal.mem_span_singleton,← localSeries_dvd_iff,hπ.dvd_iff_dvd_left]

private theorem uniformizer_pow (π : valuationSubring v)
    (hπ : Associated (X : PowerSeries k) (localSeries v π)) (n : ℕ) :
    Associated (X^n) (localSeries v (π^n)) := by
  obtain ⟨u,hu⟩ := hπ
  refine ⟨u^n,?_⟩
  rw [map_pow,← hu,mul_pow,Units.val_pow_eq_pow_val]

theorem mem_maximalIdeal_pow_iff (hu : Uniform v) (x : valuationSubring v) (n : ℕ) :
    x ∈ maximalIdeal (valuationSubring v)^n ↔ X^n ∣ localSeries v x := by
  obtain ⟨π,hπ⟩ := uniformizer_associated v hu
  rw [maximalIdeal_eq_span v π hπ,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    ← localSeries_dvd_iff,(uniformizer_pow v π hπ n).dvd_iff_dvd_left]

theorem discrete (hu : Uniform v) : IsDiscreteValuationRing (valuationSubring v) := by
  obtain ⟨π,hπ⟩ := uniformizer_associated v hu
  have hn : π ≠ 0 := by
    rintro h
    rw [h,map_zero] at hπ
    exact X_ne_zero (zero_dvd_iff.mp hπ.symm.dvd)
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨π,IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hn
    (maximalIdeal_eq_span v π hπ),?_⟩
  intro x hx
  have he : localSeries v x ≠ 0 := fun h => hx (localSeries_injective v (h.trans (map_zero _).symm))
  let n := (localSeries v x).order.toNat
  have ha : Associated (X^n) (localSeries v x) := by
    have h := isUnit_divided_by_X_pow_order he
    exact ⟨h.unit,by rw [h.unit_spec]; exact X_pow_order_mul_divXPowOrder⟩
  have hh := (uniformizer_pow v π hπ n).symm.trans ha
  exact ⟨n,associated_of_dvd_dvd ((localSeries_dvd_iff v _ _).mp hh.dvd)
    ((localSeries_dvd_iff v _ _).mp hh.symm.dvd)⟩

/-- Every series can be approximated modulo any power of the parameter
by an integral element of the original field. -/
theorem dense (hu : Uniform v) (hc : ∀ a : k, ∃ x : E, v x = inc k (C a))
    (a : PowerSeries k) (n : ℕ) :
    ∃ x : valuationSubring v, X^n ∣ a - localSeries v x := by
  obtain ⟨π,hπ⟩ := uniformizer_associated v hu
  induction n generalizing a with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := hc (constantCoeff a)
    let y : valuationSubring v := ⟨c,show integral v c from ⟨_,h⟩⟩
    have hy : localSeries v y = C (constantCoeff a) :=
      inc_inj k ((inc_localSeries v y).trans h)
    have hd : X ∣ a - localSeries v y := by rw [X_dvd_iff,hy,map_sub,constantCoeff_C,sub_self]
    obtain ⟨b,hb⟩ := hπ.dvd_iff_dvd_left.mp hd
    obtain ⟨z,hz⟩ := ih b
    refine ⟨y + π*z,?_⟩
    rw [map_add,map_mul,sub_add_eq_sub_sub,hb,← mul_sub,pow_succ']
    exact mul_dvd_mul hπ.dvd hz

open scoped Pointwise
variable (F : Type) [Field F] [Algebra F E]

theorem decomposition_eq :
    decomposition F v = (valuationSubring v).decompositionSubgroup F := by
  ext g
  rw [ValuationSubring.decompositionSubgroup,MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact (decomposition F v).inv_mem hg x
  · intro hg x
    change g • x ∈ valuationSubring v ↔ x ∈ valuationSubring v
    simpa only [hg] using (ValuationSubring.smul_mem_pointwise_smul_iff
      (g := g) (S := valuationSubring v) (x := x))

theorem lower_iff_maximalIdeal (hu : Uniform v) (r : ℕ)
    (g : (valuationSubring v).decompositionSubgroup F) :
    lower v r (g : E ≃ₐ[F] E) ↔
      ∀ x : valuationSubring v, g • x - x ∈ maximalIdeal (valuationSubring v)^(r+1) := by
  constructor
  · intro h x
    obtain ⟨b,hb,hd⟩ := h x _ (inc_localSeries v x).symm
    have he : localSeries v (g • x) = b := inc_inj k ((inc_localSeries v _).trans hb)
    rwa [mem_maximalIdeal_pow_iff v hu,map_sub,he]
  · intro h x a ha
    let y : valuationSubring v := ⟨x,show integral v x from ⟨a,ha⟩⟩
    have he : localSeries v y = a := inc_inj k ((inc_localSeries v y).trans ha)
    refine ⟨localSeries v (g • y),(inc_localSeries v (g • y)).symm,?_⟩
    have hm := h y
    rwa [mem_maximalIdeal_pow_iff v hu,map_sub,he] at hm

/-- When every constant comes from the base, every element of the
decomposition subgroup acts trivially on the residue field. -/
theorem inertia_eq_top
    (constants : ∀ a : k, ∃ b : F, v (algebraMap F E b) = inc k (C a)) :
    (valuationSubring v).inertiaSubgroup F = ⊤ := by
  apply top_unique
  intro g _
  rw [ValuationSubring.inertiaSubgroup,MonoidHom.mem_ker]
  ext z
  obtain ⟨x,rfl⟩ := residue_surjective z
  change residue _ (g • x) = residue _ x
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,
    mem_maximalIdeal_iff,map_sub,X_dvd_iff,map_sub,sub_eq_zero]
  have hg : (g : E ≃ₐ[F] E) ∈ decomposition F v := by rw [decomposition_eq]; exact g.prop
  exact residue_of_decomp v constants hg x _ _ (inc_localSeries v x).symm
    (inc_localSeries v (g • x)).symm

end Mathieu.LocalTails.Infinity
