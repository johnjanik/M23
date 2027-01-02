import M23.Wewers.IntegralMatchOrbit

/-! The inertia automorphisms extend uniquely to the completed local
ring of the tail. The action agrees with the original splitting-field
action on every integral element. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)
local notation "S" => PowerSeries k

def ExtendsAt (g : p.D) (L : S →+* S) : Prop :=
  X ∣ L X ∧ ∀ x a, p.v x = inc k a → p.v (g.val x) = inc k (L a)

omit [CharP k 23] in
theorem extension_unique {g : p.D} {L M : S →+* S}
    (hl : p.ExtendsAt g L) (hm : p.ExtendsAt g M) : L = M := by
  apply RingHom.ext
  intro a
  apply PowerSeries.ext
  intro n
  obtain ⟨x,hx⟩ := dense p.v p.uniform
    (fun b => ⟨algebraMap (RatFunc k) _ (RatFunc.C b),
      (p.extendsBase _).trans (p.constants b)⟩) a (n+1)
  have he (N : S →+* S) (hd : X ∣ N X) : PowerSeries.coeff n (N a) = PowerSeries.coeff n (N (localSeries p.v x)) := by
    have h' := map_dvd N hx
    rw [map_pow,map_sub] at h'
    have eq := X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hd _).trans h') n (Nat.lt_succ_self n)
    rwa [map_sub,sub_eq_zero] at eq
  have h0 := (inc_localSeries p.v x).symm
  rw [he L hl.1,he M hm.1,inc_inj k ((hl.2 _ _ h0).symm.trans (hm.2 _ _ h0))]

theorem extension_exists (g : p.D) :
    ∃ L : S →+* S, p.ExtendsAt g L ∧ (∀ a, L (C a) = C a) ∧
      ∃ R : S, L X = X*R ∧ constantCoeff R = p.character g := by
  let j := p.act g.val 0
  obtain ⟨R,h,hR,hj,hx,_,_⟩ := p.moves j _ (p.character_spec g).1
  obtain ⟨u,_,he⟩ := restrict_sub p.v h (p.fixed_series h hx)
  have hz : p.v (p.coord 0) = inc k (X^i.depth) := by
    rw [coord,p.value,branch,p.zero,mul_zero,add_zero,mul_one]
  have H := he _ _ hz
  rw [map_pow,sub_X,hj,← p.value,coord_apply] at H
  have eq : u = g.val := p.pair_unique (hR ▸ sub_tangent p.v u h he) (p.character_spec g).2
    (p.label.symm.injective (Subtype.ext (inv_injective (p.v.injective H))))
  subst u
  exact ⟨Infinity.sub (Nat.zero_lt_succ 0) h,
    ⟨by rw [sub_X];exact dvd_mul_right _ _,he⟩,sub_C _ _,R,sub_X _ _,hR⟩

def localAction : p.D →* (S →+* S) where
  toFun g := (p.extension_exists g).choose
  map_one' := p.extension_unique (p.extension_exists 1).choose_spec.1
    ⟨dvd_refl _,fun _ _ h => h⟩
  map_mul' g h := p.extension_unique (p.extension_exists (g*h)).choose_spec.1 (by
    obtain ⟨hg,hg'⟩ := (p.extension_exists g).choose_spec.1
    obtain ⟨hh,hh'⟩ := (p.extension_exists h).choose_spec.1
    exact ⟨hg.trans (map_dvd _ hh),fun _ _ e => hg' _ _ (hh' _ _ e)⟩)

theorem localAction_extends (g : p.D) : p.ExtendsAt g (p.localAction g) :=
  (p.extension_exists g).choose_spec.1

theorem localAction_tangent (g : p.D) :
    ∃ R : S, p.localAction g X = X*R ∧ constantCoeff R = p.character g :=
  (p.extension_exists g).choose_spec.2.2

theorem localAction_fixed (g : p.D) (q : S) (hq : p.base RatFunc.X⁻¹ = inc k q) :
    p.localAction g q = q := by
  have h := (p.extendsBase RatFunc.X⁻¹).trans hq
  have e := (p.localAction_extends g).2 _ _ h
  rw [g.val.commutes,h] at e
  exact inc_inj k e.symm

theorem localAction_injective : Function.Injective p.localAction := by
  intro g h e
  have eq (x : i.Closure k) (hx : integral p.v x) : g.val x = h.val x := by
    obtain ⟨a,ha⟩ := hx
    apply p.v.injective
    rw [(p.localAction_extends g).2 x a ha,(p.localAction_extends h).2 x a ha,e]
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  rcases integral_or_inverse p.v x with hx|hx
  · exact eq x hx
  · have he := eq x⁻¹ hx
    rw [map_inv₀,map_inv₀] at he
    exact inv_injective he

end Mathieu.LocalTails.Tail.InfinityChart
