import M23.Monodromy.Result
import M23.Wewers.InfinityResult

/-! Identify the pointed inertia group in the labelling used for the
global five-set argument and the equivariant lift. This corollary is the
only infinity result that uses the compiled marked moment calculation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
variable (i : Tail) (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)

theorem labelled_inertia :
    ∃ (p : i.InfinityChart k) (P H : Subgroup G) (e : i.Sheets k ≃ Fin 23)
      (f : G ≃* M23) (E : M23 ≃* (i.LiftField k ≃ₐ[i.LiftBase k] i.LiftField k)),
      p.Ramification P H ∧
      (∀ g : G, (f g).val = i.permutation k e g) ∧
      p.D = Subgroup.normalizer (P : Set G) ∧
      p.D.map f.toMonoidHom = Subgroup.normalizer (P.map f.toMonoidHom : Set M23) ∧
      ∀ (σ : M23) (s : i.Sheets k), E σ (i.includeW k (i.sheet k s)) =
        i.includeW k (i.sheet k (e.symm (σ.val (e s)))) := by
  obtain ⟨p,P,H,h⟩ := i.inertia_at_infinity k
  obtain ⟨e,he,_,_,E,hE⟩ := i.lifted_action k
  let f : G ≃* M23 := (MonoidHom.ofInjective (i.permutation_injective k e)).trans
    (MulEquiv.subgroupCongr he)
  refine ⟨p,P,H,e,f,E,h,fun _ => rfl,h.normalizer f,?_,hE⟩
  rw [h.normalizer f]
  exact Subgroup.map_equiv_normalizer_eq P f

end Mathieu.LocalTails.Tail
