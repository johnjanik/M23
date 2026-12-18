/- The set-theoretic gluing argument of Wewers §4.2.3, followed by the
   two-tail quotient. The inputs concern isomorphism classes. No claim
   that the formal geometry providing these inputs is implemented. -/
import M23.LocalTails
import M23.BoundaryLifting
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Mathieu.LocalTails
noncomputable section

/-- Restriction maps on isomorphism classes, after fixing the auxiliary
cover. The middle object consists of compatible lifted boundary isomorphisms.
The affine boundary problems depend on the patch. Effective formal patching and algebraization remain hypotheses. -/
abbrev Boundary {J : Type} (P : Type) (problem : P → J → BoundaryProblem) :=
  Σ p, ∀ j, (problem p j).Solution

structure Descent (P : Type) (J : Type := Bool) where
  problem : P → J → BoundaryProblem
  Formal : Type
  Lift : Type
  restrict : Formal → Boundary P problem
  complete : Lift → Formal
  patching : ∀ b, ∃! y, restrict y = b
  algebraize : ∀ y, ∃! l, complete l = y

namespace Descent
variable {P J : Type} (D : Descent P J)

def specialize (x : D.Lift) : P := (D.restrict (D.complete x)).1

private theorem bij {A B : Type} (f : A → B) (h : ∀ b, ∃! a, f a = b) :
    Function.Bijective f :=
  ⟨fun _ y e => (h (f y)).unique e rfl, fun b => (h b).exists⟩

theorem etale (p : P) : ∃! b : Boundary P D.problem, b.1 = p := by
  refine ⟨⟨p, fun _ => default⟩, rfl, ?_⟩
  rintro ⟨q,f⟩ h
  change q = p at h
  subst q
  exact congrArg (Sigma.mk p) (funext fun j => Subsingleton.elim (f j) _)

def lifting : D.Lift ≃ P :=
  Equiv.ofBijective D.specialize
    ((bij Sigma.fst D.etale).comp ((bij _ D.patching).comp (bij _ D.algebraize)))

/-- Naturality of specialization implies equivariance of the reconstructed lift. -/
theorem natural (g : D.Lift → D.Lift) (s : P → P)
    (h : ∀ l, D.specialize (g l) = s (D.specialize l)) (p : P) :
    g (D.lifting.symm p) = D.lifting.symm (s p) := by
  apply D.lifting.injective
  rw [Equiv.apply_symm_apply]
  change D.specialize _ = _
  rw [h, show D.specialize (D.lifting.symm p) = p from D.lifting.apply_symm_apply p]

/-- Conditional G-set statement for any family of boundaries. Naturality
is required on the two restriction maps and reduction of boundary data. -/
theorem equivariant {G : Type} [Group G] [MulAction G P] [MulAction G D.Lift]
    [MulAction G D.Formal] [MulAction G (Boundary P D.problem)]
    (hc : ∀ (g : G) x, D.complete (g • x) = g • D.complete x)
    (hr : ∀ (g : G) x, D.restrict (g • x) = g • D.restrict x)
    (hb : ∀ (g : G) (x : Boundary P D.problem), (g • x).1 = g • x.1) :
    (∀ (g : G) x, D.lifting (g • x) = g • D.lifting x) ∧
    (∀ (g : G) p, D.lifting.symm (g • p) = g • D.lifting.symm p) := by
  have h (g : G) (x : D.Lift) : D.specialize (g • x) = g • D.specialize x := by
    unfold specialize
    rw [hc, hr, hb]
  exact ⟨h, fun g p => (D.natural (g • ·) (g • ·) (h g) p).symm⟩

end Descent

abbrev Primitive (j : Position) := Fin (11 * jump j)
abbrev NewPatch (j : Position) := Fin (22 - jump j)
abbrev Frame (j : Position) := Primitive j × NewPatch j
abbrev Restriction (j : Position) := Fin 11 × Fin (symmetry j)
def origin (j : Position) : NewPatch j := ⟨0, by unfold jump; split <;> decide⟩
def advance {j : Position} (t : Primitive j) : Primitive j :=
  ⟨(t.val + 1) % (11 * jump j), Nat.mod_lt _ (by unfold jump; split <;> decide)⟩

/-- Ordered patch coordinates. The second coordinate enumerates the
new choices compatible with the first. No prescribed inertia action
on it, and no assumption of transitivity on all frames. -/
structure TwoTail (j : Position) (I : Equiv.Perm Points) extends Descent (Frame j) Bool where
  forget : Lift → Points
  tame : Equiv.Perm Lift
  acts : ∀ l, forget (tame l) = I (forget l)
  twist : Frame j → NewPatch j
  naturality : ∀ l, toDescent.specialize (tame l) =
    (advance (toDescent.specialize l).1, twist (toDescent.specialize l))
  scale : NewPatch j → Lift → Lift
  invisible : ∀ a l, forget (scale a l) = forget l
  primitive : ∀ a l, (toDescent.specialize (scale a l)).1 = (toDescent.specialize l).1
  free : ∀ l, Function.Injective (fun a => (toDescent.specialize (scale a l)).2)
  -- Central and primitive restrictions determine the action on primitive patches.
  move : Restriction j → Primitive j → Primitive j
  compareFrames : ∀ l m, forget l = forget m → ∃ r,
    move r (toDescent.specialize l).1 = (toDescent.specialize m).1

namespace TwoTail
variable {j : Position} {I : Equiv.Perm Points} (T : TwoTail j I)

def point (t : Primitive j) := T.forget (T.lifting.symm (t, origin j))

theorem independent (l : T.Lift) : T.forget l = T.point (T.specialize l).1 := by
  obtain ⟨a,ha⟩ := (Finite.surjective_of_injective (T.free l)) (origin j)
  have e : T.scale a l = T.lifting.symm ((T.specialize l).1, origin j) := by
    apply T.lifting.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (T.primitive a l) ha
  exact (T.invisible a l).symm.trans (congrArg T.forget e)

theorem step (t : Primitive j) : I (T.point t) = T.point (advance t) := by
  unfold point at *
  rw [← T.acts, T.independent, T.naturality,
    show T.specialize (T.lifting.symm (t, origin j)) = (t, origin j) from
      T.lifting.apply_symm_apply _]
  rfl

/-- Pick one frame per underlying cover, then record restrictions
relative to that common frame. Equal tags alone need not identify frames. -/
theorem tags : ∃ tag : Primitive j → Fin (11 * symmetry j),
    Function.Injective (fun t => (T.point t, tag t)) := by
  let base : Set.range T.point → Primitive j := fun x => Classical.choose x.property
  let ref (t : Primitive j) : Set.range T.point := ⟨T.point t, t, rfl⟩
  have acts : ∀ t, ∃ r, T.move r (base (ref t)) = t := by
    intro t
    obtain ⟨r,hr⟩ := T.compareFrames (T.lifting.symm (base (ref t), origin j))
      (T.lifting.symm (t, origin j)) (Classical.choose_spec (ref t).property)
    change T.move r (T.lifting _).1 = (T.lifting _).1 at hr
    simp only [Equiv.apply_symm_apply] at hr
    exact ⟨r,hr⟩
  choose tag h using acts
  refine ⟨fun t => finProdFinEquiv (tag t), ?_⟩
  intro t u e
  have same : ref t = ref u := Subtype.ext (congrArg Prod.fst e)
  have eq : tag t = tag u := finProdFinEquiv.injective (congrArg Prod.snd e)
  exact (h t).symm.trans (by rw [same, eq, h])

end TwoTail

variable {k : Type*} [Field k] {ζ : k}

def exponent (j : Position) : ℕ := ![6,3,9,4,8] j
def location (z : k) (j : Position) := z ^ exponent j

theorem locations_injective (hz : IsPrimitiveRoot ζ 12) :
    Function.Injective (location ζ) := by
  have lt : ∀ j, exponent j < 12 := by decide
  intro i j h
  exact (show ∀ a b, exponent a = exponent b → a = b by decide) i j
    (hz.pow_inj (lt i) (lt j) h)

private theorem residuePower (hz : IsPrimitiveRoot ζ 12) (n : ℕ) :
    ζ ^ n = ζ ^ (n % 12) := by
  conv => lhs; rw [← Nat.mod_add_div n 12, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]

theorem location_signature (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    location ζ j ≠ 1 ∧ location ζ j ^ (11 - jump j) = 1 ∧
    location ζ j ^ 23 = location ζ (flip j) := by
  have cert : ∀ i, exponent i < 12 ∧ exponent i ≠ 0 ∧
      exponent i * (11 - jump i) % 12 = 0 ∧ exponent i * 23 % 12 = exponent (flip i) :=
    by decide
  obtain ⟨lt,ne,a,b⟩ := cert j
  unfold location
  refine ⟨fun e => ne (hz.pow_inj lt (by decide : 0 < 12) (e.trans (pow_zero ζ).symm)), ?_, ?_⟩
  · rw [← pow_mul, residuePower hz, a, pow_zero]
  · rw [← pow_mul, residuePower hz, b]

theorem location_harmonic (hz : IsPrimitiveRoot ζ 12) :
    location ζ 0 = -1 := by
  have h := location_signature hz 0
  have sq : location ζ 0 ^ 2 = 1 := by
    change (ζ ^ 6) ^ 2 = 1
    rw [← pow_mul]
    exact hz.pow_eq_one
  exact (sq_eq_one_iff.mp sq).resolve_left h.1

/-- Cross-ratio of stable reduction, with its residue-field action.
Neither Frobenius on frames nor coverage by the five positions is assumed. -/
structure Reduction (z : k) where
  inertia : Equiv.Perm Points
  frob : Equiv.Perm Points
  tails : ∀ j, TwoTail j inertia
  value : Points → k
  marked : ∀ j l, value ((tails j).forget l) = location z j
  arithmetic : ∀ x, value (frob x) = value x ^ 23

namespace Reduction
variable (R : Reduction ζ)

def core (hz : IsPrimitiveRoot ζ 12) : PatchCore where
  patch j := (R.tails j).point
  tag j := Classical.choose (R.tails j).tags
  separated j := Classical.choose_spec (R.tails j).tags
  distinct j l _ _ h := locations_injective hz
    ((R.marked j _).symm.trans ((congrArg R.value h).trans (R.marked l _)))

def patchData (hz : IsPrimitiveRoot ζ 12) : PatchData where
  toPatchCore := R.core hz
  inertia := R.inertia
  frob := R.frob
  step j := (R.tails j).step
  transport j t := by
    obtain ⟨l,hl⟩ := (exhaust (R.core hz)).2.2.2.2.2 (R.frob ((R.core hz).patch j t))
    obtain ⟨u,hu⟩ := (mem_fibre _ _ _).mp hl
    have e : l = flip j := by
      apply locations_injective hz
      calc
        location ζ l = R.value ((R.core hz).patch l u) := (R.marked l _).symm
        _ = R.value (R.frob ((R.core hz).patch j t)) := congrArg R.value hu
        _ = location ζ (flip j) := by
          rw [R.arithmetic, show R.value ((R.core hz).patch j t) = location ζ j from
            R.marked j _, (location_signature hz j).2.2]
    subst l
    exact ⟨u,hu.symm⟩

theorem unique (hz : IsPrimitiveRoot ζ 12) :
    ∃! x, R.inertia x = x ∧ R.frob x = x :=
  harmonic_unique (R.patchData hz)

end Reduction
end
end Mathieu.LocalTails
