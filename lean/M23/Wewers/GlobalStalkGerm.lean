import M23.Wewers.GlobalStalkOrbit

/-! Restriction of the affine special source to the two actual
valuation rings at each marked attachment. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity IsLocalRing
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

theorem germ_equal (b : M23) (x : p.chart F) :
    valueAt (atZero k) (onLine k (x.val.1 b)) = p.tailValue F b x.val.2 := by
  obtain ⟨y,hy⟩ := x.property
  have l : localSeries (atZero k) (onLine k (x.val.1 b)) = Node.left (y.val.val b) :=
    inc_inj k ((inc_localSeries _ _).trans (hy b).1)
  have r : localSeries p.v (p.onTail F b x.val.2) = Node.right (y.val.val b) :=
    inc_inj k ((inc_localSeries _ _).trans (hy b).2)
  change PowerSeries.constantCoeff (localSeries _ _) = PowerSeries.constantCoeff (localSeries _ _)
  rw [l,r,Node.residue]

def germ (b : M23) : p.chart F →+* p.localPair where
  toFun x := ⟨(onLine k (x.val.1 b),p.onTail F b x.val.2),p.germ_equal F b x⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))

theorem germ_translate (g b : M23) (x : p.chart F) :
    p.germ F (g*b) (p.chartAction F g x) = p.germ F b x := by
  apply Subtype.ext
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change onLine k (x.val.1 (g⁻¹*(g*b))) = onLine k (x.val.1 b)
    rw [inv_mul_cancel_left]
  · change F.symm (g*b)⁻¹ (F.symm g x.val.2.val) = F.symm b⁻¹ x.val.2.val
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

theorem germ_action (b : M23) (d : p.D) (x : p.chart F) :
    p.localExpansion (p.germ F (b * F d.val) x) =
      p.nodeAction d⁻¹ (p.localExpansion (p.germ F b x)) := by
  obtain ⟨y,hy⟩ := x.property
  have eq (c : M23) : p.localExpansion (p.germ F c x) = y.val.val c :=
    Node.ext (inc_inj k ((inc_localSeries _ (onLine k (x.val.1 c))).trans (hy c).1))
      (inc_inj k ((inc_localSeries _ (p.onTail F c x.val.2)).trans (hy c).2))
  rw [eq,eq,y.val.property b d]

def stalk (b : M23) := (maximalIdeal p.localPair).comap (p.germ F b)

instance stalk_prime (b : M23) : (p.stalk F b).IsPrime := Ideal.comap_isPrime _ _

theorem stalk_nonzero (b : M23) (x : p.chart F) :
    x ∈ (p.stalk F b).primeCompl ↔ p.tailValue F b x.val.2 ≠ 0 := by
  change p.germ F b x ∉ maximalIdeal p.localPair ↔ _
  rw [LocalPair.maximal,← p.germ_equal F b x]
  rfl

theorem stalk_unit (b : M23) (x : p.chart F) :
    x ∈ (p.stalk F b).primeCompl ↔ IsUnit (p.germ F b x) := by
  change p.germ F b x ∉ maximalIdeal p.localPair ↔ _
  rw [mem_maximalIdeal,mem_nonunits_iff,not_not]

theorem germ_eq_iff (b : M23) (x y : p.chart F) :
    p.germ F b x = p.germ F b y ↔ x.val.1 b = y.val.1 b ∧ x.val.2 = y.val.2 := by
  constructor
  · intro e
    exact ⟨Subtype.ext (congrArg (fun z : p.localPair => z.val.1.val) e),
      Subtype.ext ((F.symm b⁻¹).injective (congrArg (fun z : p.localPair => z.val.2.val) e))⟩
  rintro ⟨hl,hr⟩
  exact Subtype.ext (Prod.ext (congrArg (onLine k) hl) (congrArg (p.onTail F b) hr))

end Mathieu.LocalTails.Tail.InfinityChart
