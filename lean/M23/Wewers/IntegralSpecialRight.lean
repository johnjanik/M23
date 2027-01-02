import M23.Wewers.IntegralSpecialChart

/-! After inverting the parameter of the tail axis, the central axes
vanish. The resulting open ring is precisely the overlap inside the
tail splitting field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

theorem chart_localization_right (t : p.chart F) (h₀ : t.val.1 = 0)
    (hX : t.val.2.val = algebraMap (RatFunc k) _ RatFunc.X⁻¹) :
    ∃ l : Localization.Away t →+* i.Closure k, Function.Injective l ∧
      (∀ b : p.chart F, l (algebraMap (p.chart F) _ b) = b.val.2.val) ∧
      Set.range l = Affine.away (Affine.chart i (invert k)) := by
  let S := Localization.Away t
  let g : p.chart F →+* i.Closure k :=
    (Affine.disk i k).subtype.comp ((RingHom.snd _ _).comp (p.chart F).subtype)
  let z := Affine.chart i (invert k) Polynomial.X
  have hz : z = algebraMap (RatFunc k) _ RatFunc.X⁻¹ := by
    unfold z
    rw [Affine.chart_X,invert_X]
  have ht : g t = z := hX.trans hz.symm
  have hu : IsUnit (g t) := isUnit_iff_ne_zero.mpr (by
    rw [ht,hz]
    exact (map_ne_zero _).mpr (inv_ne_zero RatFunc.X_ne_zero))
  let l : S →+* i.Closure k := IsLocalization.Away.lift t hu
  have hl (b : p.chart F) : l (algebraMap (p.chart F) S b) = b.val.2.val :=
    IsLocalization.Away.lift_eq t hu b
  have hlt : l (algebraMap (p.chart F) S t) = z := (hl t).trans ht
  refine ⟨l,?_,hl,?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers t) l).mpr
    intro a b
    refine ⟨congrArg l,fun h => ?_⟩
    have hab : a.val.2 = b.val.2 := Subtype.ext ((hl a).symm.trans (h.trans (hl b)))
    have he : t*a = t*b := by
      apply Subtype.ext
      apply Prod.ext
      · change t.val.1 * a.val.1 = t.val.1 * b.val.1
        rw [h₀,zero_mul,zero_mul]
      · exact congrArg (t.val.2 * ·) hab
    apply (IsLocalization.Away.algebraMap_isUnit (S := S) t).mul_left_cancel
    rw [← map_mul,← map_mul,he]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj t y
    have eq := congrArg l hb
    rw [map_mul,map_pow,hlt,hl,mul_comm] at eq
    exact ⟨n,(Affine.disk_iff i k _).mp (eq.symm ▸ b.val.2.property)⟩
  rintro ⟨n,hn⟩
  let d : Affine.disk i k := ⟨z^n * x,(Affine.disk_iff i k _).mpr hn⟩
  obtain ⟨b,_,hb⟩ := p.chart_right F d
  have hb' : b.val.2.val = z^(n+1) * x := by
    rw [hb,← hz,pow_succ',mul_assoc]
  let s : S := IsLocalization.Away.invSelf t
  have hs : z * l s = 1 := by
    rw [← hlt,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
  refine ⟨algebraMap (p.chart F) S b * s^(n+1),?_⟩
  rw [map_mul,hl,map_pow,hb',mul_comm _ x,mul_assoc,← mul_pow,hs,one_pow,mul_one]

theorem equiv_of_common_range {A B L : Type} [CommRing A] [CommRing B] [CommRing L]
    {f : A →+* L} {g : B →+* L} (hf : Function.Injective f) (hg : Function.Injective g)
    (he : Set.range f = Set.range g) :
    ∃ e : A ≃+* B, ∀ a, g (e a) = f a := by
  let u : A →+* g.range := f.codRestrict _ (fun a ↦
    show f a ∈ Set.range g from he ▸ Set.mem_range_self a)
  have hu : Function.Bijective u := by
    refine ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),?_⟩
    rintro ⟨x,hx⟩
    change x ∈ Set.range g at hx
    rw [← he] at hx
    obtain ⟨a,rfl⟩ := hx
    exact ⟨a,rfl⟩
  let v : B ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h ↦ hg (congrArg Subtype.val h),g.rangeRestrict_surjective⟩
  exact ⟨(RingEquiv.ofBijective u hu).trans v.symm,
    fun a ↦ congrArg Subtype.val (v.apply_symm_apply (u a))⟩

/-- Glue the finite chart to the ordinary affine tail normalization.
The node parameter pulls back to the inverse of T on this overlap. -/
theorem glue_right (t : p.chart F) (h₀ : t.val.1 = 0)
    (hX : t.val.2.val = algebraMap (RatFunc k) _ RatFunc.X⁻¹) :
    let := (Affine.chart i (AlgEquiv.refl (R := k))).toAlgebra
    let B := integralClosure (Polynomial k) (i.Closure k)
    let r := algebraMap (Polynomial k) B Polynomial.X
    let S := Localization.Away r
    ∃ e : Localization.Away t ≃+* S, ∃ g : S →+* i.Closure k, Function.Injective g ∧
      (∀ b : B, g (algebraMap B S b) = b.val) ∧
      (∀ b : p.chart F, g (e (algebraMap (p.chart F) _ b)) = b.val.2.val) ∧
      e (algebraMap (p.chart F) _ t) = IsLocalization.Away.invSelf r := by
  let u := Affine.chart i (AlgEquiv.refl (R := k))
  let := u.toAlgebra
  let B := integralClosure (Polynomial k) (i.Closure k)
  let r := algebraMap (Polynomial k) B Polynomial.X
  let S := Localization.Away r
  obtain ⟨f,hf,hf',rf⟩ := p.chart_localization_right F t h₀ hX
  obtain ⟨g,hg,hg',rg⟩ := Affine.localization i (AlgEquiv.refl (R := k))
  obtain ⟨e,he⟩ := equiv_of_common_range hf hg
    (rf.trans ((Affine.overlap i).symm.trans rg.symm))
  refine ⟨e,g,hg,hg',fun b ↦ (he _).trans (hf' b),?_⟩
  apply (IsLocalization.Away.algebraMap_isUnit (S := S) r).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  apply hg
  have hr : r.val = algebraMap (RatFunc k) (i.Closure k) RatFunc.X :=
    Affine.chart_X i (AlgEquiv.refl (R := k))
  rw [map_mul,map_one,he,hf',hX,hg',hr,← map_mul,mul_inv_cancel₀ RatFunc.X_ne_zero,map_one]

end Mathieu.LocalTails.Tail.InfinityChart
