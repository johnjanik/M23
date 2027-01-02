import M23.Wewers.GlobalFiniteCentral
import M23.Wewers.GlobalStalkExtend
import M23.Wewers.GlobalCompletionReduction
import M23.Wewers.GlobalCompletionBranchScale

/-! Horizontal action on the actual induced chart. A left translate on
functions reads the entry at the inverse group element. Consequently
the primitive *tail* tangent is 1/2 and the coordinate on the adjacent
central component is multiplied by 2. The same substitution acts on the
intermediate coordinate a = Z^23 and on the logarithmic differential. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity M23.Kit M23.Data
variable {i i' : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {q : i'.InfinityChart k}
    {P' H' : Subgroup (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k)}
    {G : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23}
    {ζ : k} {j : Position}
local notation "K" => RatFunc k
local notation "Z" => (RatFunc.X : RatFunc k)

theorem Aligned.project_parameter (h : p.Aligned P H F) (r : M23) :
    ∃ x : p.chart F, (x.val.1 r).val = RatFunc.X ∧ x.val.2 = 0 := by
  obtain ⟨s,hs,hr⟩ := representatives_at r
  let t : Algebra.adjoin k {Z} := ⟨RatFunc.X,Algebra.self_mem_adjoin_singleton _ _⟩
  have ht : valueAt (atZero k) (onLine k t) = 0 := by
    have he : localSeries (atZero k) (onLine k t) = PowerSeries.X := by
      apply inc_inj k
      rw [inc_localSeries]
      exact atZero_X
    change PowerSeries.constantCoeff (localSeries (atZero k) (onLine k t)) = 0
    rw [he,PowerSeries.constantCoeff_X]
  obtain ⟨x,hx,he⟩ := h.extend_functions s hs (fun _ => t) 0
    (fun _ => ht.trans (map_zero _).symm)
  exact ⟨x,by rw [← hr,hx],he⟩

theorem Aligned.project_action (h : p.Aligned P H F) (r : M23) (d : inertia)
    (x : p.chart F) :
    ((p.chartAction F (r*d.val*r⁻¹) x).val.1 r).val =
      stretch (h.nonzero d⁻¹) (x.val.1 r).val := by
  change (x.val.1 ((r*d.val*r⁻¹)⁻¹*r)).val = _
  rw [show (r*d.val*r⁻¹)⁻¹*r = r*(d⁻¹).val by change _ = r*d.val⁻¹;group]
  exact h.coordinate d⁻¹ r x

theorem Aligned.central_kernel (h : p.Aligned P H F) (r : M23) (d : inertia) :
    (∀ x : p.chart F, (p.chartAction F (r*d.val*r⁻¹) x).val.1 r = x.val.1 r) ↔
      d.val ∈ wild := by
  rw [← Subgroup.inv_mem_iff,← show (d⁻¹).val = d.val⁻¹ from rfl,← h.marked_kernel]
  constructor
  · intro e
    obtain ⟨x,hx,_⟩ := h.project_parameter r
    have he := h.project_action r d x
    rw [e,hx,stretch_X] at he
    apply RatFunc.C_injective
    rw [map_one]
    exact mul_right_cancel₀ RatFunc.X_ne_zero (he.symm.trans (one_mul _).symm)
  · intro he x
    have hn : stretch (h.nonzero d⁻¹) = AlgHom.id k K :=
      function_ext (by rw [stretch_X,he,map_one,one_mul];rfl)
    exact Subtype.ext ((h.project_action r d x).trans (by rw [hn];rfl))

theorem Special.chart_horizontal (a : p.Special P H F j (2 : k)⁻¹)
    (b : q.Special P' H' G j (2 : k)) (α : K ≃ₐ[k] K)
    (hα : α Z = RatFunc.C 2 * Z) (r : M23) :
    (∀ x : p.chart F, ((p.chartAction F (r*horizontal j*r⁻¹) x).val.1 r).val =
      α (x.val.1 r).val) ∧
    (∀ x : q.chart G, ((q.chartAction G (r*horizontal j*r⁻¹) x).val.1 r).val =
      α.symm (x.val.1 r).val) := by
  let d : inertia := ⟨horizontal j,horizontal_inertia j⟩
  have ha : a.aligned.markedCharacter d⁻¹ = 2 := by
    have he := congrArg a.aligned.markedCharacter (inv_mul_cancel d)
    rw [map_mul,map_one,show a.aligned.markedCharacter d = _ from a.marked_horizontal] at he
    exact (eq_inv_of_mul_eq_one_left he).trans (inv_inv _)
  have hb : b.aligned.markedCharacter d⁻¹ = (2:k)⁻¹ := by
    have he := congrArg b.aligned.markedCharacter (inv_mul_cancel d)
    rw [map_mul,map_one,show b.aligned.markedCharacter d = _ from b.marked_horizontal] at he
    exact eq_inv_of_mul_eq_one_left he
  have hp : stretch (a.aligned.nonzero d⁻¹) = α.toAlgHom :=
    function_ext (by rw [stretch_X,ha];exact hα.symm)
  have hq : stretch (b.aligned.nonzero d⁻¹) = α.symm.toAlgHom := by
    apply function_ext
    apply α.injective
    rw [stretch_X,hb,map_mul,show α (RatFunc.C (2:k)⁻¹) = RatFunc.C (2:k)⁻¹ from α.commutes _,
      hα,← mul_assoc,← map_mul,inv_mul_cancel₀ (Central.primitive_two.ne_zero (by decide)),map_one,
      one_mul]
    exact (α.apply_symm_apply _).symm
  exact ⟨fun x => (a.aligned.project_action r d x).trans (DFunLike.congr_fun hp _),
    fun x => (b.aligned.project_action r d x).trans (DFunLike.congr_fun hq _)⟩

theorem horizontal_dlog (hz : IsPrimitiveRoot ζ 12) (j : Position)
    (α : K ≃ₐ[k] K) (hα : α Z = RatFunc.C 2 * Z) :
    let f := Central.ratio (11-jump j) 2 (location ζ (flip j))
    let w := Central.coordinateDerivative k f / f
    f ≠ 0 ∧ α w * Central.coordinateDerivative k (α Z) =
      (Central.multiplier (11-jump j) : K) * w := by
  intro f w
  obtain ⟨hn,hw⟩ := Central.actual_dlog hz j
  have hm : (Central.multiplier (11-jump j) : K) = 2 ^ jump j := by
    have he : ∀ l, (Central.multiplier (11-jump l) : ZMod 23) = 2 ^ jump l := by decide
    simpa only [map_natCast,map_pow,map_ofNat] using congrArg (ZMod.castHom (dvd_refl 23) K) (he j)
  have hd : Central.coordinateDerivative k (α Z) = 2 := by
    rw [hα,Derivation.leibniz,Central.coordinate_X,Central.coordinate_C,smul_zero,add_zero,
      smul_eq_mul,mul_one,map_ofNat]
  refine ⟨hn,?_⟩
  change w = _ at hw
  rw [hd,hm,hw]
  have e : α (Central.omegaAt (RatFunc.C (location ζ j)) j Z) =
      Central.omegaAt (RatFunc.C (location ζ j)) j (2*Z) := by
    simp only [Central.omegaAt,map_mul,map_div₀,map_sub,map_pow,map_one,map_ofNat,hα,
      show α (RatFunc.C (location ζ j)) = RatFunc.C (location ζ j) from α.commutes _]
  rw [e]
  exact Central.omega_character _ _ _


local notation "A" => Algebra.adjoin k {Z}
local notation "T" => (Subtype.mk RatFunc.X (Algebra.self_mem_adjoin_singleton k RatFunc.X) : A)

def valueOnLine (u : k) : A →ₐ[k] k :=
  (Polynomial.aeval u).comp (Polynomial.algEquivOfTranscendental k Z
    RatFunc.transcendental_X).symm.toAlgHom

omit [CharP k 23] in
theorem value_parameter (u : k) : valueOnLine u T = u := by
  let e := Polynomial.algEquivOfTranscendental k Z RatFunc.transcendental_X
  have he : e Polynomial.X = T := by
    unfold e;rw [Polynomial.algEquivOfTranscendental_apply,Polynomial.aeval_X]
  change Polynomial.aeval u (e.symm _) = u
  rw [← he,e.symm_apply_apply,Polynomial.aeval_X]

omit [CharP k 23] in
theorem value_scaled (u : k) {v : k} (hv : v ≠ 0) (x y : A)
    (h : y.val = stretch hv x.val) : valueOnLine u y = valueOnLine (v*u) x := by
  obtain ⟨f,rfl⟩ := (Polynomial.algEquivOfTranscendental k Z RatFunc.transcendental_X).surjective x
  rw [Polynomial.algEquivOfTranscendental_apply] at h ⊢
  have e : y = Polynomial.aeval (algebraMap k A v * T) f := by
    apply Subtype.ext
    rw [h]
    change stretch hv ((A).val (Polynomial.aeval T f)) =
      (A).val (Polynomial.aeval (algebraMap k A v * T) f)
    rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply,map_mul,AlgHom.commutes]
    exact congrArg (fun z => Polynomial.aeval z f) (stretch_X hv)
  rw [e,← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
    map_mul,AlgHom.commutes,value_parameter,value_parameter]
  rfl

def readMark (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) (r : M23) (u : k) :
    p.chart F →+* k where
  toFun x := valueOnLine u (x.val.1 r)
  map_zero' := map_zero _
  map_one' := map_one _
  map_add' _ _ := map_add _ _ _
  map_mul' _ _ := map_mul _ _ _

theorem Aligned.linear_projection (h : p.Aligned P H F) (r : M23) (c : k) :
    ∃ x : p.chart F, ∀ u : k, p.readMark F r u x = c*u := by
  obtain ⟨s,hs,hr⟩ := representatives_at r
  let t := algebraMap k A c * T
  have ht : valueAt (atZero k) (onLine k T) = 0 := by
    have he : localSeries (atZero k) (onLine k T) = PowerSeries.X := by
      apply inc_inj k
      rw [inc_localSeries]
      exact atZero_X
    change PowerSeries.constantCoeff (localSeries (atZero k) (onLine k T)) = 0
    rw [he,PowerSeries.constantCoeff_X]
  obtain ⟨x,hx,_⟩ := h.extend_functions s hs (fun _ => t) 0 (by
    intro c
    unfold t
    rw [map_mul,map_mul,ht,mul_zero,map_zero])
  refine ⟨x,fun u => ?_⟩
  change valueOnLine u (x.val.1 r) = _
  rw [← hr,hx]
  unfold t
  rw [map_mul,AlgHom.commutes,value_parameter]
  rfl

theorem Aligned.read_surjective (h : p.Aligned P H F) (r : M23) (u : k) (hu : u ≠ 0) :
    Function.Surjective (p.readMark F r u) := by
  intro v
  obtain ⟨x,hx⟩ := h.linear_projection r (v/u)
  exact ⟨x,(hx u).trans (div_mul_cancel₀ _ hu)⟩

theorem Aligned.distinct_marks (h : p.Aligned P H F) (r : M23) (u v : k) (hv : v ≠ 0)
    (e : RingHom.ker (p.readMark F r u) = RingHom.ker (p.readMark F r v)) : u = v := by
  obtain ⟨x,hx⟩ := h.linear_projection r 1
  obtain ⟨y,hy⟩ := h.linear_projection r u
  have hm : y - x*x ∈ RingHom.ker (p.readMark F r u) := by
    rw [RingHom.mem_ker,map_sub,map_mul,hx,hy,one_mul,sub_self]
  rw [e,RingHom.mem_ker,map_sub,map_mul,hx,hy,one_mul,sub_eq_zero] at hm
  exact mul_right_cancel₀ hv hm

theorem Aligned.read_action (h : p.Aligned P H F) (r : M23) (u : k) (d : inertia)
    (x : p.chart F) :
    p.readMark F r u (p.chartAction F (r*d.val*r⁻¹) x) =
      p.readMark F r (h.markedCharacter d⁻¹*u) x :=
  value_scaled u (h.nonzero d⁻¹) _ _ (h.project_action r d x)


/-- Marks on distinct central components yield distinct prime ideals. -/
theorem Aligned.mark_component (h : p.Aligned P H F) (r s : M23)
    (u v : k) (hu : u ≠ 0)
    (e : RingHom.ker (p.readMark F r u) = RingHom.ker (p.readMark F s v)) :
    (QuotientGroup.mk r : Centre) = QuotientGroup.mk s := by
  classical
  by_contra he
  obtain ⟨l,hl,hr⟩ := representatives_at r
  let t : Centre → A := fun c => if c = QuotientGroup.mk r then T else 0
  have ht : valueAt (atZero k) (onLine k T) = 0 := by
    have hs : localSeries (atZero k) (onLine k T) = PowerSeries.X := by
      apply inc_inj k
      rw [inc_localSeries]
      exact atZero_X
    change PowerSeries.constantCoeff (localSeries (atZero k) (onLine k T)) = 0
    rw [hs,PowerSeries.constantCoeff_X]
  obtain ⟨x,hx,_⟩ := h.extend_functions l hl t 0 (by
    intro c
    rw [map_zero]
    unfold t
    split
    · exact ht
    · rw [map_zero,map_zero])
  have hs : x.val.1 s = 0 := by
    let c : Centre := QuotientGroup.mk s
    let d : inertia := ⟨(l c)⁻¹*s,QuotientGroup.eq.mp (hl c)⟩
    have hd : l c * d.val = s := mul_inv_cancel_left _ _
    have hh := h.coordinate d (l c) x
    rw [hd,hx,show t c = 0 from ite_eq_right (Ne.symm he)] at hh
    exact Subtype.ext (hh.trans (map_zero _))
  have hx' : x ∈ RingHom.ker (p.readMark F r u) := by
    rw [e,RingHom.mem_ker]
    change valueOnLine v (x.val.1 s) = 0
    rw [hs,map_zero]
  change valueOnLine u (x.val.1 r) = 0 at hx'
  rw [← hr,hx,show t (QuotientGroup.mk r) = T from ite_eq_left rfl,value_parameter] at hx'
  exact hu hx'

theorem Aligned.mark_stabilizer (h : p.Aligned P H F) (r : M23) (u : k) (hu : u ≠ 0)
    (g : M23) :
    Ideal.comap (p.chartAction F g) (RingHom.ker (p.readMark F r u)) =
      RingHom.ker (p.readMark F r u) ↔ r⁻¹*g*r ∈ wild := by
  have e (hd : r⁻¹*g*r ∈ inertia) :
      Ideal.comap (p.chartAction F g) (RingHom.ker (p.readMark F r u)) =
        RingHom.ker (p.readMark F r u) ↔ r⁻¹*g*r ∈ wild := by
    let d : inertia := ⟨_,hd⟩
    have hd' : r*d.val*r⁻¹ = g := by change r*(r⁻¹*g*r)*r⁻¹ = g;group
    have he : Ideal.comap (p.chartAction F g) (RingHom.ker (p.readMark F r u)) =
        RingHom.ker (p.readMark F r (h.markedCharacter d⁻¹*u)) := by
      ext x
      change p.readMark F r u (p.chartAction F g x) = 0 ↔ _ = 0
      rw [← hd',h.read_action r u d x]
    rw [he,← Subgroup.inv_mem_iff,← show (d⁻¹).val = (r⁻¹*g*r)⁻¹ from rfl,← h.marked_kernel]
    constructor
    · intro eq
      exact mul_right_cancel₀ hu ((h.distinct_marks _ _ _ hu eq).trans (one_mul _).symm)
    · intro eq;rw [eq,one_mul]
  constructor
  · intro he
    have hh := h.mark_component r (g⁻¹*r) u u hu he.symm
    have hd : r⁻¹*(g⁻¹*r) ∈ inertia := QuotientGroup.eq.mp hh
    have hg := inertia.inv_mem hd
    rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv] at hg
    exact (e hg).mp he
  · intro hw
    exact (e ((show wild ≤ inertia from Subgroup.le_normalizer) hw)).mpr hw

theorem marked_sections (hz : IsPrimitiveRoot ζ 12) (j : Position) (s : Bool) (l : Fin 11) :
    centralMark ζ j (s,l)^23 = Central.Branch.point 2 ζ j s l ∧
      centralMark ζ j (s,Central.rotate l) = 2 * centralMark ζ j (s,l) := by
  have hc (m : Fin 11) : centralMark ζ j (s,m)^23 = Central.Branch.point 2 ζ j s m := by
    rw [Central.Branch.point,Central.two_index]
    cases s
    · rw [show Central.Branch.scale ζ j false = 1 from rfl,one_mul]
      exact (mark_frobenius hz j m).1
    · exact (mark_frobenius hz j m).2
  refine ⟨hc l,?_⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply frobenius_inj k 23
  rw [map_mul,map_ofNat,frobenius_def,frobenius_def,hc,hc]
  exact Central.Branch.point_rotate Central.primitive_two _ _ _ _

theorem Special.read_horizontal (a : p.Special P H F j (2 : k)⁻¹)
    (hz : IsPrimitiveRoot ζ 12) (r : M23) (s : Bool) (l : Fin 11) (x : p.chart F) :
    p.readMark F r (centralMark ζ j (s,l)) (p.chartAction F (r*horizontal j*r⁻¹) x) =
      p.readMark F r (centralMark ζ j (s,Central.rotate l)) x := by
  let d : inertia := ⟨horizontal j,horizontal_inertia j⟩
  have ha : a.aligned.markedCharacter d⁻¹ = 2 := by
    have he := congrArg a.aligned.markedCharacter (inv_mul_cancel d)
    rw [map_mul,map_one,show a.aligned.markedCharacter d = _ from a.marked_horizontal] at he
    exact (eq_inv_of_mul_eq_one_left he).trans (inv_inv _)
  rw [(marked_sections hz j s l).2,← ha]
  exact a.aligned.read_action _ _ d _

/-- The central action is expressed on functions. In each translated
component the same horizontal generator acts by the given automorphism
and by its inverse in the reciprocal coordinate. -/
structure CharacterCompatibility (j : Position) (ζ : k)
    (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
    (q : i'.InfinityChart k) (G : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23)
    (α : K ≃ₐ[k] K) : Prop where
  parameter : ∀ r : M23,
    (∃ x : p.chart F, (x.val.1 r).val = RatFunc.X ∧ x.val.2 = 0) ∧
    (∃ y : q.chart G, (y.val.1 r).val = RatFunc.X ∧ y.val.2 = 0)
  kernel : ∀ r (d : inertia),
    (∀ x : p.chart F, (p.chartAction F (r*d.val*r⁻¹) x).val.1 r = x.val.1 r) ↔
      d.val ∈ wild
  induced : ∀ r : M23,
    (∀ x : p.chart F, ((p.chartAction F (r*horizontal j*r⁻¹) x).val.1 r).val =
      α (x.val.1 r).val) ∧
    (∀ x : q.chart G, ((q.chartAction G (r*horizontal j*r⁻¹) x).val.1 r).val =
      α.symm (x.val.1 r).val)
  generator : Subgroup.zpowers (horizontal j) = tame
  relation : G₂ * horizontal j = horizontal j * G₂ ^ Central.multiplier (11-jump j)
  scale : α Z = RatFunc.C 2 * Z
  intermediate : α (Z^23) = RatFunc.C 2 * Z^23
  kummer : α (Central.reducedY ζ j) =
    Central.reducedY ζ j ^ Central.multiplier (11-jump j) *
      Central.correction (11-jump j) (RatFunc.C 2) (RatFunc.C (location ζ (flip j))) (Z^23)
  eigenform : let f := Central.ratio (11-jump j) 2 (location ζ (flip j))
              let w := Central.coordinateDerivative k f / f
              f ≠ 0 ∧ α w * Central.coordinateDerivative k (α Z) =
                (Central.multiplier (11-jump j) : K) * w
  marked : ∀ (r : M23) s l, let u := centralMark ζ j (s,l)
                              let I := RingHom.ker (p.readMark F r u)
                              u^23 = Central.Branch.point 2 ζ j s l ∧ I.IsMaximal ∧
                                (∀ g, Ideal.comap (p.chartAction F g) I = I ↔ r⁻¹*g*r ∈ wild) ∧
                                ∀ x, p.readMark F r u (p.chartAction F (r*horizontal j*r⁻¹) x) =
                                  p.readMark F r (centralMark ζ j (s,Central.rotate l)) x

theorem Special.character_compatibility (a : p.Special P H F j (2 : k)⁻¹)
    (b : q.Special P' H' G j (2 : k)) (hz : IsPrimitiveRoot ζ 12)
    (α : K ≃ₐ[k] K) (hα : α Z = RatFunc.C 2 * Z) :
    CharacterCompatibility j ζ p F q G α := by
  refine ⟨fun r => ⟨a.aligned.project_parameter r,b.aligned.project_parameter r⟩,
    a.aligned.central_kernel,a.chart_horizontal b α hα,Marking.horizontal_generates j,
    a.conjugation,hα,?_,?_,horizontal_dlog hz j α hα,?_⟩
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    have he : (RatFunc.C 2 : K)^23 = RatFunc.C 2 := by
      rw [← frobenius_def,map_ofNat,map_ofNat]
    rw [map_pow,hα,mul_pow,he]
  · obtain ⟨_,_,β,_,_,_,_,_,_,hβ,h,_⟩ := Central.reduced_action hz j
    have e : α.toAlgHom = β.toAlgHom := function_ext (hα.trans hβ.symm)
    exact (DFunLike.congr_fun e _).trans h
  · intro r s l u I
    have hn : u ≠ 0 := (central_distinct hz j).2 _
    exact ⟨(marked_sections hz j s l).1,
      RingHom.ker_isMaximal_of_surjective _ (a.aligned.read_surjective r u hn),
      a.aligned.mark_stabilizer r u hn,a.read_horizontal hz r s l⟩

end Mathieu.LocalTails.Tail.InfinityChart
