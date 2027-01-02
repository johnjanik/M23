import M23.Geometric.Arithmetic
import M23.Geometric.Decomposition

/-!
The relative inertia and decomposition images on all seven geometric points
of the displayed coefficient algebra, with their exact orbit sizes.
-/
set_option autoImplicit false
namespace M23Audit.Chart
open NumberField Ideal Hurwitz ResidueAction
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- The full relative decomposition group image in a given ordering. -/
def decompositionImage (Q : Ideal (𝓞 K)) (π : 𝓞 K) (e : Pt K ≃ Fin 7) :
    Set (Equiv.Perm (Fin 7)) :=
  {g | ∃ σ : Gal(K/ℚ), σ ∈ MulAction.stabilizer Gal(K/ℚ) Q ∧
    σ ((π : K)^2) = (π : K)^2 ∧ ∀ x, e (σ.toAlgHom.comp x) = g (e x)}

/-- The full relative inertia group image in a given ordering. -/
def inertiaImage (Q : Ideal (𝓞 K)) (π : 𝓞 K) (e : Pt K ≃ Fin 7) :
    Set (Equiv.Perm (Fin 7)) :=
  {g | ∃ σ : Gal(K/ℚ), σ ∈ Q.inertia Gal(K/ℚ) ∧
    σ ((π : K)^2) = (π : K)^2 ∧ ∀ x, e (σ.toAlgHom.comp x) = g (e x)}

private theorem identify_perm {X : Type*} (e : X ≃ Fin 7) (f : X → Fin 7)
    {g h : Equiv.Perm (Fin 7)} (hg : ∀ x, f x = g (e x)) (hh : ∀ x, f x = h (e x)) : g = h := by
  apply Equiv.ext
  intro j
  obtain ⟨x,rfl⟩ := e.surjective j
  exact (hg x).symm.trans (hh x)

variable {Q : Ideal (𝓞 K)} [Q.LiesOver (span {(23 : ℤ)})]
variable {π i : 𝓞 K}

/-- The two relative inertia permutations are exactly the trivial action
and the transposition in each double fibre simultaneously. -/
theorem Realization.inertia_eq (d : Realization Q π i) (hπ : π^4 = -23) :
    inertiaImage Q π d.order = {1,I} := by
  have := d.isMax
  have := characteristic Q
  ext g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ,hs,hb,hg⟩
    have h := inertia_image Q π i hπ d.read σ hs hb
    rcases h with h|h
    · exact Or.inl (identify_perm d.order _ hg h)
    · exact Or.inr (identify_perm d.order _ hg h)
  · rintro (rfl|rfl)
    · exact ⟨1,(Q.inertia _).one_mem,rfl,fun _ => rfl⟩
    · exact ⟨d.τ,d.inert,by rw [map_pow,d.negates,neg_sq],d.actI⟩

theorem Realization.decomposition_eq (d : Realization Q π i) (hπ : π^4 = -23) (hi : i^2 = -1) :
    decompositionImage Q π d.order = {1,I,F,I*F} := by
  have := d.isMax
  have := characteristic Q
  ext g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ,hs,hb,hg⟩
    have h := decomposition_image Q π i hπ hi d.read σ hs hb
    rcases h with h|h|h|h
    · exact Or.inl (identify_perm d.order _ hg h)
    · exact Or.inr (Or.inl (identify_perm d.order _ hg h))
    · exact Or.inr (Or.inr (Or.inl (identify_perm d.order _ hg h)))
    · exact Or.inr (Or.inr (Or.inr (identify_perm d.order _ hg h)))
  · have ht := Ideal.inertia_le_stabilizer Q d.inert
    have hf := d.frobenius.mem_stabilizer
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨1,(MulAction.stabilizer _ Q).one_mem,rfl,fun _ => rfl⟩
    · exact ⟨d.τ,ht,by rw [map_pow,d.negates,neg_sq],d.actI⟩
    · exact ⟨d.φ,hf,by rw [map_pow,d.fixes],d.actF⟩
    · refine ⟨d.τ*d.φ,(MulAction.stabilizer _ Q).mul_mem ht hf,?_,?_⟩
      · rw [map_pow,AlgEquiv.mul_apply,d.fixes,d.negates,neg_sq]
      · intro x
        change d.order (d.τ.toAlgHom.comp (d.φ.toAlgHom.comp x)) = I (F (d.order x))
        rw [d.actI,d.actF]

/-- Orbit of an algebra map, with no labelling in the definition. -/
def decompositionOrbit (Q : Ideal (𝓞 K)) (π : 𝓞 K) (x : Pt K) : Set (Pt K) :=
  {y | ∃ σ : Gal(K/ℚ), σ ∈ MulAction.stabilizer Gal(K/ℚ) Q ∧
    σ ((π : K)^2) = (π : K)^2 ∧ σ.toAlgHom.comp x = y}

def orbitBlock (j : Fin 7) : Finset (Fin 7) :=
  if j = 0 then {0} else if j.val < 3 then {1,2} else {3,4,5,6}

private theorem orbit_computation (j : Fin 7) :
    ({j,I j,F j,I (F j)} : Finset (Fin 7)) = orbitBlock j :=
  (show ∀ l : Fin 7, ({l,I l,F l,I (F l)} : Finset (Fin 7)) = orbitBlock l by decide) j

private def on_points (e : Pt K ≃ Fin 7) (σ : Gal(K/ℚ)) : Equiv.Perm (Fin 7) :=
  e.permCongr {
    toFun := fun x => σ.toAlgHom.comp x
    invFun := fun x => σ.symm.toAlgHom.comp x
    left_inv := fun x => AlgHom.ext (fun a => σ.symm_apply_apply (x a))
    right_inv := fun x => AlgHom.ext (fun a => σ.apply_symm_apply (x a))
  }

private theorem on_points_apply (e : Pt K ≃ Fin 7) (σ : Gal(K/ℚ)) (x : Pt K) :
    e (σ.toAlgHom.comp x) = on_points e σ (e x) := by
  rw [on_points,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem Realization.orbit_eq (d : Realization Q π i) (hπ : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) : d.order '' decompositionOrbit Q π x = (orbitBlock (d.order x) : Set (Fin 7)) := by
  have key : d.order '' decompositionOrbit Q π x =
      (fun g : Equiv.Perm (Fin 7) => g (d.order x)) '' decompositionImage Q π d.order := by
    ext j
    constructor
    · rintro ⟨y,⟨σ,hs,hb,rfl⟩,rfl⟩
      exact ⟨on_points d.order σ, ⟨σ,hs,hb,on_points_apply _ _⟩,
        (on_points_apply _ _ _).symm⟩
    · rintro ⟨g,⟨σ,hs,hb,hg⟩,rfl⟩
      exact ⟨_,⟨σ,hs,hb,rfl⟩,hg x⟩
  rw [key,d.decomposition_eq hπ hi,← orbit_computation]
  simp

theorem Realization.orbit_size (d : Realization Q π i) (hπ : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) : (decompositionOrbit Q π x).ncard =
      if d.order x = 0 then 1 else if (d.order x).val < 3 then 2 else 4 := by
  rw [← Set.ncard_image_of_injective _ d.order.injective,d.orbit_eq hπ hi,
    Set.ncard_coe_finset]
  exact (show ∀ j : Fin 7, (orbitBlock j).card =
    if j = 0 then 1 else if j.val < 3 then 2 else 4 by decide) _

/-- Concrete, unconditional existence for the joint splitting field. -/
theorem concrete_orbits :
    ∃ (q : Ideal (𝓞 N)) (π i : 𝓞 N) (d : Realization q π i),
      q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧ i^2 = -1 ∧
      inertiaImage q π d.order = {1,I} ∧
      decompositionImage q π d.order = {1,I,F,I*F} ∧
      ∀ x, d.order '' decompositionOrbit q π x = (orbitBlock (d.order x) : Set (Fin 7)) ∧
        (decompositionOrbit q π x).ncard =
          if d.order x = 0 then 1 else if (d.order x).val < 3 then 2 else 4 := by
  obtain ⟨q,π,i,hq,h23,hπ,hi,⟨d⟩⟩ := inhabited
  exact ⟨q,π,i,d,hq,h23,hπ,hi,d.inertia_eq hπ,d.decomposition_eq hπ hi,
    fun x => ⟨d.orbit_eq hπ hi x,d.orbit_size hπ hi x⟩⟩

end
end M23Audit.Chart
