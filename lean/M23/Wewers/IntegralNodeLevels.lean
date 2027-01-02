import M23.Wewers.IntegralNodeFibre

/-! The thickness ideal (maximal ideal of R, u+v) gives a cofinal
sequence of neighbourhoods of the node. All of its powers retain the
same quadratic presentation over the truncated coefficient ring. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] (c : R) (hc : ¬ IsUnit c)

def baseIdeal (R : Type) [CommRing R] [IsLocalRing R] : Ideal R[X] :=
  (maximalIdeal R).map C ⊔ Ideal.span {X}

def thick := (baseIdeal R).map (AdjoinRoot.of (relation c))

theorem base_mem {a : R} (ha : a ∈ maximalIdeal R) :
    algebraMap R (Chart c) a ∈ thick c :=
  Ideal.mem_map_of_mem _ (Submodule.mem_sup_left (Ideal.mem_map_of_mem C ha) :
    C a ∈ baseIdeal R)

theorem sum_mem : u c + v c ∈ thick c := by
  rw [v,add_sub_cancel]
  exact Ideal.mem_map_of_mem _ (Submodule.mem_sup_right (Ideal.subset_span (by simp) :
    X ∈ (Ideal.span {X} : Ideal R[X])) : X ∈ baseIdeal R)

theorem thick_le : thick c ≤ nodeIdeal c hc := by
  unfold thick baseIdeal
  rw [Ideal.map_le_iff_le_comap,sup_le_iff,Ideal.map_le_iff_le_comap,
    Ideal.span_singleton_le_iff_mem]
  constructor
  · intro x hx
    change origin c hc (algebraMap R (Chart c) x) = 0
    rw [AlgHom.commutes,ResidueField.algebraMap_eq]
    exact (residue_eq_zero_iff x).mpr hx
  · change origin c hc (AdjoinRoot.of (relation c) X) = 0
    have h := origin_v c hc
    rwa [v,map_sub,origin_u,sub_zero] at h

theorem nodeIdeal_eq : nodeIdeal c hc = thick c ⊔ Ideal.span {u c} := by
  refine le_antisymm ?_ (sup_le (thick_le c hc) ((Ideal.span_singleton_le_iff_mem _).mpr
    (show u c ∈ nodeIdeal c hc from origin_u c hc)))
  let J : Ideal (Chart c) := thick c ⊔ Ideal.span {u c}
  let q := Ideal.Quotient.mkₐ R J
  have zero (x : Chart c) (hx : x ∈ J) : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have qu : q (u c) = 0 := zero _ (Submodule.mem_sup_right (Ideal.subset_span (by simp)))
  have qv : q (v c) = 0 := by
    have h := zero _ (Submodule.mem_sup_left (sum_mem c))
    rwa [map_add,qu,zero_add] at h
  let f : ResidueField R →ₐ[R] (Chart c ⧸ J) :=
    Ideal.Quotient.liftₐ (maximalIdeal R) (Algebra.ofId R _) (by
      intro a ha
      change algebraMap R _ a = 0
      rw [← q.commutes]
      exact zero _ (Submodule.mem_sup_left (base_mem c ha)))
  have eq : q = f.comp (origin c hc) := by
    apply ext
    · rw [AlgHom.comp_apply,origin_u,map_zero,qu]
    · rw [AlgHom.comp_apply,origin_v,map_zero,qv]
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  rw [eq,AlgHom.comp_apply,show origin c hc x = 0 from hx,map_zero]

theorem cofinal : nodeIdeal c hc ^ 2 ≤ thick c ∧ thick c ≤ nodeIdeal c hc := by
  refine ⟨?_,thick_le c hc⟩
  rw [nodeIdeal_eq,pow_two,Ideal.sup_mul,Ideal.mul_sup (Ideal.span {u c})]
  refine sup_le Ideal.mul_le_left (sup_le Ideal.mul_le_right ?_)
  rw [← pow_two,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]
  have he : u c ^ 2 = u c * (u c + v c) - algebraMap R (Chart c) c := by
    rw [mul_add,uv,add_sub_cancel_right,pow_two]
  rw [he]
  exact (thick c).sub_mem ((thick c).mul_mem_left _ (sum_mem c)) (base_mem c hc)

theorem layer (n : ℕ) :
    ∃ e : (Chart c ⧸ thick c ^ n) ≃+*
      AdjoinRoot ((relation c).map (Ideal.Quotient.mk (baseIdeal R ^ n))),
    ∀ g, e (Ideal.Quotient.mk _ (AdjoinRoot.mk (relation c) g)) =
      AdjoinRoot.mk _ (g.map (Ideal.Quotient.mk (baseIdeal R ^ n))) := by
  unfold thick
  rw [← Ideal.map_pow]
  exact ⟨(AdjoinRoot.quotEquivQuotMap _ _).toRingEquiv,
    fun g => AdjoinRoot.quotEquivQuotMap_apply_mk _ g _⟩

end Mathieu.LocalTails.IntegralNode
