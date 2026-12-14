/-
Lifts of a tuple to a semidirect product, and parabolic cohomology [GM, Corollary 4.4].

Let a group `Γ` act on a vector space `V` and let `g` be a tuple of `Γ` with product one.
A *lift* of `g` to the semidirect product `V ⋊ Γ` is a tuple `((a i, g i))`.  This file
proves:

* the lift has product one exactly when `a` satisfies the cocycle relation, and its `i`-th
  entry is conjugate to the trivial lift `(0, g i)` by a translation exactly when `a i` lies
  in the image of `g i - 1`; so the lifts with these two properties are the parabolic
  cocycles (`mem_Zpar_iff_lift`);
* two lifts are conjugate by a translation exactly when the cocycles differ by a coboundary
  (`lift_conj_iff`);
* hence `H1par` is in bijection with the classes of such lifts (`liftEquiv`);
* over `𝔽₂`, when the tuple generates `Γ`, the module `V` is irreducible and `H¹(Γ, V) = 0`,
  a lift generates `V ⋊ Γ` exactly when its class is not zero (`closure_lift_eq_top_iff`).
-/
import M23.Parabolic
import Mathlib.Data.ZMod.Basic

namespace Parabolic

open Module

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The semidirect product `V ⋊ Γ`: pairs `(v, γ)` with the product
`(v, γ) (w, δ) = (v + γ w, γ δ)`. -/
@[ext] structure Semi (ρ : Representation k Γ V) where
  /-- The component in `V`. -/
  vec : V
  /-- The component in `Γ`. -/
  elt : Γ

namespace Semi

variable {ρ : Representation k Γ V}

instance : Mul (Semi ρ) := ⟨fun x y => ⟨x.vec + ρ x.elt y.vec, x.elt * y.elt⟩⟩

instance : One (Semi ρ) := ⟨⟨0, 1⟩⟩

instance : Inv (Semi ρ) := ⟨fun x => ⟨-(ρ x.elt⁻¹ x.vec), x.elt⁻¹⟩⟩

@[simp] theorem mul_vec (x y : Semi ρ) : (x * y).vec = x.vec + ρ x.elt y.vec := rfl

@[simp] theorem mul_elt (x y : Semi ρ) : (x * y).elt = x.elt * y.elt := rfl

@[simp] theorem one_vec : (1 : Semi ρ).vec = 0 := rfl

@[simp] theorem one_elt : (1 : Semi ρ).elt = 1 := rfl

@[simp] theorem inv_vec (x : Semi ρ) : x⁻¹.vec = -(ρ x.elt⁻¹ x.vec) := rfl

@[simp] theorem inv_elt (x : Semi ρ) : x⁻¹.elt = x.elt⁻¹ := rfl

instance : Group (Semi ρ) where
  mul_assoc x y z := by
    ext
    · simp only [mul_vec, mul_elt, map_add, map_mul_apply, add_assoc]
    · simp only [mul_elt, mul_assoc]
  one_mul x := by
    ext
    · simp
    · simp
  mul_one x := by
    ext
    · simp
    · simp
  inv_mul_cancel x := by
    ext
    · simp
    · simp

/-- The projection to `Γ`. -/
def proj (ρ : Representation k Γ V) : Semi ρ →* Γ where
  toFun := elt
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_apply (x : Semi ρ) : proj ρ x = x.elt := rfl

/-- The translation by a vector: the element `(v, 1)`. -/
def tr (v : V) : Semi ρ := ⟨v, 1⟩

/-- The trivial lift of an element: `(0, γ)`. -/
def triv (γ : Γ) : Semi ρ := ⟨0, γ⟩

@[simp] theorem tr_vec (v : V) : (tr v : Semi ρ).vec = v := rfl

@[simp] theorem tr_elt (v : V) : (tr v : Semi ρ).elt = 1 := rfl

@[simp] theorem triv_vec (γ : Γ) : (triv γ : Semi ρ).vec = 0 := rfl

@[simp] theorem triv_elt (γ : Γ) : (triv γ : Semi ρ).elt = γ := rfl

theorem tr_zero : (tr 0 : Semi ρ) = 1 := rfl

theorem tr_add (v w : V) : (tr (v + w) : Semi ρ) = tr v * tr w := by
  ext
  · simp
  · simp

theorem tr_neg (v : V) : (tr (-v) : Semi ρ) = (tr v)⁻¹ := by
  ext
  · simp
  · simp

/-- Conjugation by a translation. -/
theorem tr_conj (n : V) (x : Semi ρ) :
    tr n * x * (tr n)⁻¹ = ⟨x.vec - (ρ x.elt n - n), x.elt⟩ := by
  ext
  · simp
    abel
  · simp

/-- Conjugation of a translation by any element. -/
theorem conj_tr (x : Semi ρ) (v : V) : x * tr v * x⁻¹ = tr (ρ x.elt v) := by
  ext
  · simp [← map_mul_apply]
  · simp

variable (ρ) in
/-- As a set, `V ⋊ Γ` is the product. -/
def equivProd : Semi ρ ≃ V × Γ where
  toFun x := (x.vec, x.elt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (ρ) in
/-- The order of `V ⋊ Γ`. -/
theorem card : Nat.card (Semi ρ) = Nat.card V * Nat.card Γ := by
  rw [Nat.card_congr (equivProd ρ), Nat.card_prod]

end Semi

variable (ρ : Representation k Γ V) {r : ℕ} (g : Fin r → Γ)

/-- The tuple of `V ⋊ Γ` above `g` with components `a` in `V`. -/
def lift (a : Fin r → V) : Fin r → Semi ρ := fun i => ⟨a i, g i⟩

theorem prod_take_lift (a : Fin r → V) (m : ℕ) (hm : m ≤ r) :
    ((List.ofFn (lift ρ g a)).take m).prod = ⟨part ρ g a m, pre g m⟩ := by
  induction m with
  | zero =>
    ext
    · simp
    · simp
  | succ m ih =>
    have hm' : m < r := hm
    rw [List.prod_take_succ _ _ (by simp [hm']), ih hm'.le]
    ext
    · simp [lift, part_succ, ext0, hm']
    · simpa [lift] using (pre_succ g ⟨m, hm'⟩).symm

/-- The product of a lift: the relation in `V` and the product in `Γ`. -/
theorem prod_lift (a : Fin r → V) :
    (List.ofFn (lift ρ g a)).prod = ⟨rel ρ g a, (List.ofFn g).prod⟩ := by
  have h := prod_take_lift ρ g a r le_rfl
  rw [List.take_of_length_le (by simp), ← rel_eq_part, pre_length] at h
  exact h

variable {ρ g}

/-- **Parabolic cocycles are lifts**: the lift with components `a` has product one and
entries conjugate to the trivial lifts by translations exactly when `a` is a parabolic
cocycle. -/
theorem mem_Zpar_iff_lift (hg : (List.ofFn g).prod = 1) (a : Fin r → V) :
    a ∈ Zpar ρ g ↔ (List.ofFn (lift ρ g a)).prod = 1 ∧
      ∀ i, ∃ n : V, Semi.tr n * Semi.triv (g i) * (Semi.tr n)⁻¹ = lift ρ g a i := by
  rw [mem_Zpar, prod_lift, hg]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · constructor
    · intro h
      rw [h]
      rfl
    · intro h
      exact congrArg Semi.vec h
  · constructor
    · rintro ⟨v, hv⟩
      refine ⟨-v, ?_⟩
      rw [Semi.tr_conj]
      ext
      · simp only [Semi.triv_vec, Semi.triv_elt, lift, zero_sub, map_neg, ← hv]
        abel
      · rfl
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      have h := congrArg Semi.vec hn
      rw [Semi.tr_conj] at h
      simp only [Semi.triv_vec, Semi.triv_elt, lift, zero_sub] at h
      rw [← h, map_neg]
      abel

/-- **Coboundaries are conjugations**: two lifts are conjugate by a translation exactly when
their components differ by a coboundary. -/
theorem lift_conj_iff (a a' : Fin r → V) :
    (∃ n : V, ∀ i, Semi.tr n * lift ρ g a i * (Semi.tr n)⁻¹ = lift ρ g a' i) ↔
      a - a' ∈ Bpar ρ g := by
  rw [mem_Bpar]
  refine exists_congr fun n => forall_congr' fun i => ?_
  rw [Semi.tr_conj]
  constructor
  · intro h
    have h' := congrArg Semi.vec h
    simp only [lift] at h'
    rw [Pi.sub_apply, ← h']
    abel
  · intro h
    ext
    · simp only [lift]
      rw [h, Pi.sub_apply]
      abel
    · rfl

/-- A lift is conjugate to the trivial lift by a translation exactly when its components
are a coboundary. -/
theorem trivial_lift_conj_iff (a : Fin r → V) :
    (∃ n : V, ∀ i, Semi.tr n * Semi.triv (g i) * (Semi.tr n)⁻¹ = lift ρ g a i) ↔
      a ∈ Bpar ρ g := by
  have h := lift_conj_iff (ρ := ρ) (g := g) 0 a
  rw [zero_sub, neg_mem_iff] at h
  exact h

variable (ρ g)

/-- The lifts of `g` with product one whose entries are conjugate to the trivial lifts by
translations. -/
def Lifts : Set (Fin r → Semi ρ) :=
  {G | (∀ i, (G i).elt = g i) ∧ (List.ofFn G).prod = 1 ∧
    ∀ i, ∃ n : V, Semi.tr n * Semi.triv (g i) * (Semi.tr n)⁻¹ = G i}

/-- Conjugacy of lifts by a translation. -/
def liftSetoid : Setoid (Lifts ρ g) where
  r G G' := ∃ n : V, ∀ i, Semi.tr n * G.1 i * (Semi.tr n)⁻¹ = G'.1 i
  iseqv :=
    { refl := fun G => ⟨0, fun i => by rw [Semi.tr_zero]; group⟩
      symm := by
        rintro G G' ⟨n, hn⟩
        refine ⟨-n, fun i => ?_⟩
        rw [← hn i, Semi.tr_neg]
        group
      trans := by
        rintro G G' G'' ⟨n, hn⟩ ⟨n', hn'⟩
        refine ⟨n' + n, fun i => ?_⟩
        rw [← hn' i, ← hn i, Semi.tr_add]
        group }

variable {ρ g}

theorem lift_mem_Lifts (hg : (List.ofFn g).prod = 1) {a : Fin r → V} (ha : a ∈ Zpar ρ g) :
    lift ρ g a ∈ Lifts ρ g :=
  ⟨fun _ => rfl, ((mem_Zpar_iff_lift hg a).mp ha).1, ((mem_Zpar_iff_lift hg a).mp ha).2⟩

theorem eq_lift_of_mem_Lifts (hg : (List.ofFn g).prod = 1) {G : Fin r → Semi ρ}
    (hG : G ∈ Lifts ρ g) : ∃ a ∈ Zpar ρ g, G = lift ρ g a := by
  have e : G = lift ρ g (fun i => (G i).vec) := funext fun i => Semi.ext rfl (hG.1 i)
  refine ⟨fun i => (G i).vec, (mem_Zpar_iff_lift hg _).mpr ⟨?_, ?_⟩, e⟩
  · rw [← e]
    exact hG.2.1
  · rw [← e]
    exact hG.2.2

variable (ρ g)

/-- The class of lifts attached to a parabolic cocycle. -/
def liftClass (hg : (List.ofFn g).prod = 1) (a : Zpar ρ g) : Quotient (liftSetoid ρ g) :=
  Quotient.mk _ ⟨lift ρ g a, lift_mem_Lifts hg a.2⟩

variable {ρ g}

theorem liftClass_eq_iff (hg : (List.ofFn g).prod = 1) (a a' : Zpar ρ g) :
    liftClass ρ g hg a = liftClass ρ g hg a' ↔
      (a : Fin r → V) - (a' : Fin r → V) ∈ Bpar ρ g := by
  rw [← lift_conj_iff]
  exact Quotient.eq (r := liftSetoid ρ g)

variable (ρ g)

/-- **Lifts and parabolic cohomology** [GM, Corollary 4.4]: `H1par` is in bijection with
the classes, under conjugation by translations, of the lifts of the tuple to `V ⋊ Γ` that
have product one and whose entries are conjugate to the trivial lifts. -/
noncomputable def liftEquiv (hg : (List.ofFn g).prod = 1) :
    H1par ρ g ≃ Quotient (liftSetoid ρ g) :=
  Equiv.ofBijective
    (Quotient.lift (s := ((Bpar ρ g).submoduleOf (Zpar ρ g)).quotientRel)
      (liftClass ρ g hg) (fun a a' h => by
        rw [liftClass_eq_iff]
        exact (Submodule.quotientRel_def ((Bpar ρ g).submoduleOf (Zpar ρ g))).mp h))
    (by
      constructor
      · intro x y
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ y
        intro h
        have h' : liftClass ρ g hg a = liftClass ρ g hg a' := h
        rw [liftClass_eq_iff] at h'
        exact (Submodule.Quotient.eq _).mpr h'
      · intro y
        obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.mk_surjective y
        obtain ⟨a, ha, rfl⟩ := eq_lift_of_mem_Lifts hg hG
        exact ⟨Submodule.Quotient.mk ⟨a, ha⟩, rfl⟩)

theorem liftEquiv_mk (hg : (List.ofFn g).prod = 1) (a : Zpar ρ g) :
    liftEquiv ρ g hg (Submodule.Quotient.mk a) = liftClass ρ g hg a := rfl

/-! ### Which lifts generate -/

variable {ρ g}

/-- Every crossed homomorphism from `Γ` to `V` is principal: `H¹(Γ, V) = 0`. -/
def H1Vanishes (ρ : Representation k Γ V) : Prop :=
  ∀ z : Γ → V, (∀ γ δ, z (γ * δ) = z γ + ρ γ (z δ)) → ∃ m : V, ∀ γ, ρ γ m - m = z γ

/-- The complement of `V` in `V ⋊ Γ` attached to a vector `m`: the elements
`(γ m - m, γ)`.  It is the conjugate of the trivial copy of `Γ` by a translation. -/
def Semi.complement (ρ : Representation k Γ V) (m : V) : Subgroup (Semi ρ) where
  carrier := {x | x.vec = ρ x.elt m - m}
  one_mem' := by
    show (1 : Semi ρ).vec = ρ (1 : Semi ρ).elt m - m
    simp
  mul_mem' := by
    intro x y hx hy
    show (x * y).vec = ρ (x * y).elt m - m
    rw [Semi.mul_vec, Semi.mul_elt, show x.vec = _ from hx, show y.vec = _ from hy,
      map_mul_apply, map_sub]
    abel
  inv_mem' := by
    intro x hx
    show x⁻¹.vec = ρ x⁻¹.elt m - m
    rw [Semi.inv_vec, Semi.inv_elt, show x.vec = _ from hx, map_sub, ← map_mul_apply,
      inv_mul_cancel, map_one]
    simp

theorem Semi.mem_complement {m : V} {x : Semi ρ} :
    x ∈ Semi.complement ρ m ↔ x.vec = ρ x.elt m - m := Iff.rfl

/-- The lift attached to a coboundary generates a subgroup of a complement. -/
theorem closure_lift_le_complement {a : Fin r → V} {m : V} (hm : ∀ i, ρ (g i) m - m = a i) :
    Subgroup.closure (Set.range (lift ρ g a)) ≤ Semi.complement ρ m := by
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact (hm i).symm

/-- The lift attached to a coboundary does not generate `V ⋊ Γ`, unless `V = 0`. -/
theorem closure_lift_ne_top [Nontrivial V] {a : Fin r → V} (ha : a ∈ Bpar ρ g) :
    Subgroup.closure (Set.range (lift ρ g a)) ≠ ⊤ := by
  obtain ⟨m, hm⟩ := mem_Bpar.mp ha
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro h
  have h1 : (Semi.tr v : Semi ρ) ∈ Semi.complement ρ m :=
    closure_lift_le_complement hm (by rw [h]; trivial)
  rw [Semi.mem_complement] at h1
  simp at h1
  exact hv h1

end Parabolic

namespace Parabolic

variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (ρ : Representation (ZMod 2) Γ V) {r : ℕ} (g : Fin r → Γ)

/-- **Lifts that are not coboundaries generate.**  Over `𝔽₂`, suppose the tuple generates
`Γ`, the module `V` is irreducible, and `H¹(Γ, V) = 0`.  Then a lift whose components are
not a coboundary generates `V ⋊ Γ`.

The subgroup `K` generated by the lift maps onto `Γ`, so its translations form a submodule
of `V`.  If this is everything, `K` is everything.  If it is zero, `K` is the graph of a
crossed homomorphism, which is principal, and the lift is a coboundary. -/
theorem closure_lift_eq_top (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hirr : ∀ S : Submodule (ZMod 2) V, (∀ γ, S ≤ S.comap (ρ γ)) → S = ⊥ ∨ S = ⊤)
    (hH1 : H1Vanishes ρ) {a : Fin r → V} (ha : a ∉ Bpar ρ g) :
    Subgroup.closure (Set.range (lift ρ g a)) = ⊤ := by
  obtain ⟨K, hK⟩ : ∃ K, K = Subgroup.closure (Set.range (lift ρ g a)) := ⟨_, rfl⟩
  rw [← hK]
  have hlift : ∀ i, lift ρ g a i ∈ K := fun i => by
    rw [hK]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  -- `K` maps onto `Γ`
  have hproj : ∀ γ : Γ, ∃ y ∈ K, y.elt = γ := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (Set.range g) := by
      rw [hgen]
      trivial
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨lift ρ g a i, hlift i, rfl⟩
    | one => exact ⟨1, K.one_mem, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨u * w, K.mul_mem hu hw, rfl⟩
    | inv x _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u⁻¹, K.inv_mem hu, rfl⟩
  -- the translations in `K`
  let S : Submodule (ZMod 2) V :=
    { carrier := {v | Semi.tr v ∈ K}
      add_mem' := fun {v w} hv hw => by
        show Semi.tr (v + w) ∈ K
        rw [Semi.tr_add]
        exact K.mul_mem hv hw
      zero_mem' := by
        show Semi.tr 0 ∈ K
        rw [Semi.tr_zero]
        exact K.one_mem
      smul_mem' := fun c v hv => by
        have hc : c = 0 ∨ c = 1 := by
          revert c
          decide
        rcases hc with rfl | rfl
        · show Semi.tr ((0 : ZMod 2) • v) ∈ K
          rw [zero_smul, Semi.tr_zero]
          exact K.one_mem
        · show Semi.tr ((1 : ZMod 2) • v) ∈ K
          rw [one_smul]
          exact hv }
  have hS : ∀ v, v ∈ S ↔ Semi.tr v ∈ K := fun _ => Iff.rfl
  have hstable : ∀ γ, S ≤ S.comap (ρ γ) := by
    intro γ v hv
    obtain ⟨y, hy, rfl⟩ := hproj γ
    rw [Submodule.mem_comap, hS, ← Semi.conj_tr]
    exact K.mul_mem (K.mul_mem hy ((hS v).mp hv)) (K.inv_mem hy)
  -- an element of `K` over `1` is a translation in `S`
  have hker : ∀ x ∈ K, x.elt = 1 → x.vec ∈ S := by
    intro x hx h1
    rw [hS]
    have : (Semi.tr x.vec : Semi ρ) = x := Semi.ext rfl h1.symm
    rw [this]
    exact hx
  rcases hirr S hstable with h0 | h1
  · -- `K` is a complement
    exfalso
    apply ha
    have huniq : ∀ y ∈ K, ∀ y' ∈ K, y.elt = y'.elt → y = y' := by
      intro y hy y' hy' h
      have h2 := hker (y * y'⁻¹) (K.mul_mem hy (K.inv_mem hy')) (by simp [h])
      rw [h0, Submodule.mem_bot] at h2
      have h3 : y * y'⁻¹ = 1 := Semi.ext h2 (by simp [h])
      exact mul_inv_eq_one.mp h3
    choose s hsK hs using hproj
    have hz : ∀ γ δ, (s (γ * δ)).vec = (s γ).vec + ρ γ (s δ).vec := by
      intro γ δ
      have e : s (γ * δ) = s γ * s δ :=
        huniq _ (hsK _) _ (K.mul_mem (hsK γ) (hsK δ)) (by simp [hs])
      rw [e, Semi.mul_vec, hs]
    obtain ⟨m, hm⟩ := hH1 (fun γ => (s γ).vec) hz
    rw [mem_Bpar]
    refine ⟨m, fun i => ?_⟩
    have e : s (g i) = lift ρ g a i := huniq _ (hsK _) _ (hlift i) (by rw [hs]; rfl)
    have h := hm (g i)
    simp only [e] at h
    exact h
  · -- `K` is everything
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ := hproj x.elt
    have h2 : (Semi.tr (x * y⁻¹).vec : Semi ρ) = x * y⁻¹ := Semi.ext rfl (by simp [hyx])
    have h3 : Semi.tr (x * y⁻¹).vec ∈ K := by
      rw [← hS, h1]
      trivial
    rw [h2] at h3
    have h4 := K.mul_mem h3 hy
    rwa [inv_mul_cancel_right] at h4

/-- Under the same hypotheses, and `V ≠ 0`: a lift generates `V ⋊ Γ` exactly when its
components are not a coboundary. -/
theorem closure_lift_eq_top_iff [Nontrivial V] (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hirr : ∀ S : Submodule (ZMod 2) V, (∀ γ, S ≤ S.comap (ρ γ)) → S = ⊥ ∨ S = ⊤)
    (hH1 : H1Vanishes ρ) (a : Fin r → V) :
    Subgroup.closure (Set.range (lift ρ g a)) = ⊤ ↔ a ∉ Bpar ρ g :=
  ⟨fun h ha => closure_lift_ne_top ha h, closure_lift_eq_top ρ g hgen hirr hH1⟩

/-- **The nonzero classes are the generating lifts** [GM, Corollary 4.4].  Under the same
hypotheses, a lift in the class attached to `x ∈ H¹par` generates `V ⋊ Γ` exactly when
`x ≠ 0`. -/
theorem generates_iff_ne_zero [Nontrivial V] (hg : (List.ofFn g).prod = 1)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hirr : ∀ S : Submodule (ZMod 2) V, (∀ γ, S ≤ S.comap (ρ γ)) → S = ⊥ ∨ S = ⊤)
    (hH1 : H1Vanishes ρ) (x : H1par ρ g) (G : Lifts ρ g)
    (hG : liftEquiv ρ g hg x = Quotient.mk (liftSetoid ρ g) G) :
    Subgroup.closure (Set.range (G : Fin r → Semi ρ)) = ⊤ ↔ x ≠ 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨G, hGm⟩ := G
  obtain ⟨a', ha', rfl⟩ := eq_lift_of_mem_Lifts hg hGm
  rw [liftEquiv_mk] at hG
  have h1 : (a : Fin r → V) - a' ∈ Bpar ρ g := (liftClass_eq_iff hg a ⟨a', ha'⟩).mp hG
  rw [closure_lift_eq_top_iff ρ g hgen hirr hH1, Ne, H1par.mk_eq_zero]
  constructor
  · intro h h2
    apply h
    have := (Bpar ρ g).sub_mem h2 h1
    rwa [sub_sub_cancel] at this
  · intro h h2
    apply h
    have := (Bpar ρ g).add_mem h1 h2
    rwa [sub_add_cancel] at this

end Parabolic
