import M23.Geometric.Marked
import M23.Geometric.FullImage

/-!
Build the patch data on the labelled seven points using normalized local
parameters. No choice of the rational Nielsen row enters this construction.
The tag assignment presents the fibres as finite sets. It makes no claim to
construct a formal lift of a cover.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open Mathieu Mathieu.LocalTails M23Audit.Joint Hurwitz NumberField Ideal ResidueAction

abbrev Choice (j : Position) := Fin (11 * jump j)
abbrev Tag (j : Position) := Fin (11 * symmetry j)

def slot (j : Position) (t : Choice j) : Fin 7 :=
  if h : j.val < 3 then ⟨j.val, by omega⟩ else ⟨2*j.val-3+t.val%2, by omega⟩

def tag (j : Position) (t : Choice j) : Tag j :=
  ⟨if j.val < 3 then t.val else t.val / 2, by
    have := t.isLt
    unfold jump at this
    unfold symmetry
    split <;> split_ifs at * <;> omega⟩

def recover (s : Fin 7) (tagNo : ℕ) : ℕ :=
  if s.val < 3 then tagNo else 2 * tagNo + (s.val - 3) % 2

def next (j : Position) (t : Choice j) : Choice j :=
  ⟨(t.val + 1) % (11 * jump j), Nat.mod_lt _ (by unfold jump; split <;> decide)⟩

def other (j : Position) (t : Choice j) : Choice (flip j) :=
  ⟨t.val % 2, by unfold jump; split <;> omega⟩

set_option maxHeartbeats 3000000 in
theorem codes : ∀ (j : Position) (t : Choice j),
    recover (slot j t) (tag j t).val = t.val ∧
    pos (slot j t) = j ∧
    I (slot j t) = slot j (next j t) ∧
    F (slot j t) = slot (flip j) (other j t) := by decide +kernel

def orderedPatch (e : Fin 7 ≃ Points) : PatchData where
  patch j t := e (slot j t)
  tag := tag
  separated j := by
    intro t u h
    have hs : slot j t = slot j u := e.injective (congrArg Prod.fst h)
    have ht : tag j t = tag j u := congrArg Prod.snd h
    apply Fin.ext
    rw [← (codes j t).1, ← (codes j u).1, hs, ht]
  distinct j l t u h := by
    have hs : slot j t = slot l u := e.injective h
    rw [← (codes j t).2.1, ← (codes l u).2.1, hs]
  inertia := e.permCongr I
  frob := e.permCongr F
  step j t := by
    change e.permCongr I (e (slot j t)) = e (slot j (next j t))
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, (codes j t).2.2.1]
  transport j t := by
    refine ⟨other j t, ?_⟩
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, (codes j t).2.2.2]

def ordering : Fin 7 ≃ Points :=
  (Equiv.ofBijective (fun i : Fin 7 =>
    (⟨Nielsen.cls (T i), ⟨T i, T_mem i, rfl⟩⟩ : Points)) (by
      constructor
      · intro i j h
        exact cls_T_injective (congrArg Subtype.val h)
      · rintro ⟨x,hx⟩
        rw [NiIn_eq] at hx
        obtain ⟨i,rfl⟩ := hx
        exact ⟨i,rfl⟩))

variable {K : Type*} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} {π i : 𝓞 K}
variable (R : Realization Q π i) (e : Pt K ≃ Points)

def Realization.patch : PatchData := orderedPatch (R.order.symm.trans e)

theorem Realization.aligned : Aligned (R.patch e) (e.symm.trans R.order) := by
  intro j t
  change pos (R.order (e.symm (e (R.order.symm (slot j t))))) = j
  rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply,(codes j t).2.1]

theorem Realization.square (x : Points) : (R.patch e).frob ((R.patch e).frob x) = x := by
  let u := R.order.symm.trans e
  change u.permCongr F (u.permCongr F x) = x
  rw [Equiv.permCongr_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply,
      show ∀ j, F (F j) = j by decide,Equiv.apply_symm_apply]

theorem Realization.atPlace : Nonempty (AtPlace Q π (R.patch e) e) :=
  aligned_at_place R _ e (R.aligned e) (R.square e)

theorem Realization.geometric [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23]
    (hp : π^4 = -23) (hi : i^2 = -1) (x : Pt K) (j : Position) :
    letI := Ideal.Quotient.field Q
    Marked Q π x (location (zeta (Ideal.Quotient.mk Q i)) j) ↔
      e x ∈ fibre (R.patch e) j := by
  let := Ideal.Quotient.field Q
  have ri : (Ideal.Quotient.mk Q i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  rw [marked_iff R hp hi,(R.aligned e).fibre_iff,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact ⟨fun h => (locations_injective (primitive ri) h).symm,fun h => by rw [h]⟩

/-- The original JointDescent predicate, now realized for every labelling.
The patch is read off from the arithmetic branches of that labelling. -/
theorem compatible_for_every_labelling (e : Pt N ≃ Points) :
    ∃ D : PatchData, Nonempty (Compatible D e) := by
  obtain ⟨_,_,_,_,_,_,_,⟨d⟩⟩ := inhabited
  exact ⟨d.patch e,⟨(d.atPlace e).some.toCompatible⟩⟩

def rational : A →ₐ[ℚ] ℚ := (homEquiv ℚ).symm ⟨0,Or.inl rfl⟩

theorem rational_zero : coord ((Algebra.ofId ℚ K).comp rational) = 0 := by
  have h : rational (AdjoinRoot.root poly) = 0 :=
    congrArg Subtype.val ((homEquiv ℚ).apply_symm_apply ⟨0,Or.inl rfl⟩)
  change (Algebra.ofId ℚ K) (rational (AdjoinRoot.root poly)) = 0
  rw [h,map_zero]

theorem rational_unique : ∃! _ : A →ₐ[ℚ] ℚ, True := by
  obtain ⟨_,_,_,_,_,_,_,⟨d⟩⟩ := inhabited
  let a := d.order.trans ordering
  obtain ⟨_,⟨c⟩⟩ := compatible_for_every_labelling a
  exact ⟨rational,trivial,fun z _ => (at_most_one c).elim z rational⟩

/-- One place and one arithmetic calculation work for every choice of
Nielsen labelling. Only the presentation of the patch changes. -/
theorem geometric_compatibility :
    ∃ (q : Ideal (𝓞 N)) (π i : 𝓞 N) (d : Realization q π i),
      q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧ π^4 = -23 ∧ i^2 = -1 ∧
      inertiaImage q π d.order = {1,I} ∧
      decompositionImage q π d.order = {1,I,F,I*F} ∧
      ∀ a : Pt N ≃ Points, ∃ D : PatchData,
        Nonempty (AtPlace q π D a) ∧
        Nonempty (Compatible D a) ∧
        (letI := d.isMax
         letI := Ideal.Quotient.field q
         ∀ x j, Marked q π x (location (zeta (Ideal.Quotient.mk q i)) j) ↔
           a x ∈ fibre D j) ∧
        (∀ y : A →ₐ[ℚ] ℚ, y = rational) := by
  obtain ⟨q,π,i,hq,h23,hp,hi,⟨d⟩⟩ := inhabited
  have := d.isMax
  have := characteristic q
  refine ⟨q,π,i,d,hq,h23,hp,hi,d.inertia_eq hp,d.decomposition_eq hp hi,?_⟩
  intro a
  obtain ⟨c⟩ := d.atPlace a
  exact ⟨d.patch a,⟨c⟩,⟨c.toCompatible⟩,d.geometric a hp hi,
    fun _ => (at_most_one c.toCompatible).elim _ _⟩

/-- No arbitrary choice of the lift on the two double fibres is justified.
For previously constructed data satisfying the marked comparison, an
involution on the seven points is necessary and sufficient. -/
theorem existing_patch_iff [Q.LiesOver (span {(23:ℤ)})] (hp : π^4 = -23) (hi : i^2 = -1)
    (D : PatchData) (mark : letI := R.isMax
      letI := Ideal.Quotient.field Q
      ∀ j t, Marked Q π (e.symm (D.patch j t)) (location (zeta (Ideal.Quotient.mk Q i)) j)) :
    Nonempty (AtPlace Q π D e) ↔ ∀ x, D.frob (D.frob x) = x := by
  have := R.isMax
  have := characteristic Q
  refine ⟨?_,marked_compatible R hp hi D e mark⟩
  rintro ⟨c⟩ x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← c.frob,← c.frob]
  apply congrArg e
  apply R.order.injective
  have acts := decomposition_image Q π i hp hi R.read c.f c.isFrob.mem_stabilizer c.overBaseF
  rcases acts with h|h|h|h
  · rw [h,h]
  · rw [h,h]; exact (show ∀ j, I (I j) = j by decide) _
  · rw [h,h]; exact (show ∀ j, F (F j) = j by decide) _
  · rw [h,h]; exact (show ∀ j, I (F (I (F j))) = j by decide) _

end M23Audit.Chart
