import M23.Achiral
import M23.LocalTails
import M23.Normalizer

/-!
Independent comparison of the recorded loops with Janik’s ordered triples.
Source: research-reflexivity/frontier-math-m23-cover-investigation,
3f6ab4be53dd4320d90d1ec62932bdcd8d588f75, verification/hurwitz_branch_cycle_summary.json.
The seven records are in class ID order. The indices here are 0-based,
the permutation images in the three source lists are 1-based.

This certifies the permutation step. The derivation of these lists by
analytic continuation is external. A local label is not an embedding index.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Branch
open M23.Kit M23.Data Nielsen Mathieu Mathieu.LocalTails

private def readable (xs : List Pair) : List (List ℕ) :=
  xs.map fun p => (List.range 23).map fun i => ap p.1 i + 1

def oneLoopL : List Pair := [
  (28174827666164610563908053519042771, 28174827666164610563908053519042771),
  (25328552269640335023281416781793700, 25328552269640335023281416781793700),
  (17045587026708642639063534152530988, 17045587026708642639063534152530988),
  (29189621658496257564157098248903076, 29189621658496257564157098248903076),
  (26436150782107287560286471002882082, 26436150782107287560286471002882082),
  (13356543082396581214239847395493925, 13356543082396581214239847395493925),
  (28178112730621477461962513401218121, 28178112730621477461962513401218121)]

theorem oneLoop_images : readable oneLoopL = [
  [20,7,3,9,13,15,2,17,4,10,11,12,5,14,6,16,8,18,21,1,19,23,22],
  [5,14,3,4,1,6,10,8,12,7,11,9,21,2,15,16,22,19,18,23,13,17,20],
  [13,2,16,19,22,6,21,10,9,8,11,12,1,23,17,3,15,18,4,20,7,5,14],
  [5,14,7,17,1,6,3,8,9,10,15,12,13,2,11,22,4,20,21,18,19,16,23],
  [3,2,1,4,10,17,13,8,19,5,11,22,7,14,20,16,6,18,9,15,23,12,21],
  [6,2,3,5,4,1,7,13,21,22,23,12,8,14,20,16,17,19,18,15,9,10,11],
  [10,3,2,16,5,17,18,14,9,1,15,12,13,8,11,4,6,7,19,20,21,23,22]] := by decide +kernel

theorem oneLoop_ok : oneLoopL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

def oneLoop (j : Fin 7) : P23 := permAt oneLoopL oneLoop_ok j

@[codes] theorem code_oneLoop (j : Fin 7) : code (oneLoop j) = (oneLoopL.getD j idPair).1 :=
  code_permAt _ _ _
@[codes] theorem code_oneLoop_inv (j : Fin 7) :
    code (oneLoop j)⁻¹ = (oneLoopL.getD j idPair).2 := code_permAt_inv _ _ _

def zeroLoopL : List Pair := [
  (752326093003834573476695809268355, 20933018438580502809405952870065494),
  (22890140760163648995082659995846229, 11709766062603571058411061879379014),
  (12353795585939339111694171316295843, 7000649518907473549810731693645961),
  (26855583293969453106370229763575249, 27531210846701986661082031236128387),
  (9268484761464904365771072510020876, 21348596109064355025935142076162439),
  (18803952980192341978378738852732108, 24835077257521026654361426441081968),
  (11183675465980782529625012682768006, 26693762315008519042144374455058572)]

theorem zeroLoop_images : readable zeroLoopL = [
  [4,21,7,11,22,9,17,20,5,3,2,10,8,12,14,15,23,6,13,16,18,19,1],
  [22,19,2,9,4,3,1,6,17,23,8,11,20,7,12,14,16,15,13,5,10,21,18],
  [4,6,7,13,2,23,15,19,3,1,16,11,22,12,8,5,9,20,21,14,18,17,10],
  [18,15,4,1,6,7,22,3,5,20,12,9,17,10,13,19,16,14,8,11,2,23,21],
  [13,9,20,6,4,10,17,1,3,21,19,11,2,7,22,14,23,12,15,18,16,5,8],
  [13,7,8,2,22,3,10,21,5,14,4,6,11,20,12,19,1,9,17,23,18,16,15],
  [7,21,16,13,2,10,5,17,6,19,8,15,1,11,14,18,3,4,22,12,23,20,9]] := by decide +kernel

theorem zeroLoop_ok : zeroLoopL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

def zeroLoop (j : Fin 7) : P23 := permAt zeroLoopL zeroLoop_ok j

@[codes] theorem code_zeroLoop (j : Fin 7) : code (zeroLoop j) = (zeroLoopL.getD j idPair).1 :=
  code_permAt _ _ _
@[codes] theorem code_zeroLoop_inv (j : Fin 7) :
    code (zeroLoop j)⁻¹ = (zeroLoopL.getD j idPair).2 := code_permAt_inv _ _ _

def infLoopL : List Pair := [
  (5868828165142200448654054193800263, 25496856252560268432213276293924424),
  (15924610640789453523786785492178419, 23859744916076755423505916693427760),
  (25275091888025107728904470885804163, 9676856714472666220973878538162354),
  (27927637959147333115501751116895784, 24274804671331389634940019592544595),
  (12393267298646022806329842600123784, 9471315431628443567894934870047302),
  (15842726422494723747280110842287211, 25295116805220213244243320545259719),
  (24178742945649141899395387485131269, 11182409515916688510687990417591953)]

theorem infLoop_images : readable infLoopL = [
  [8,3,10,6,19,16,11,7,1,12,4,14,9,15,18,20,13,21,2,23,22,17,5],
  [20,16,6,5,7,8,21,11,15,14,12,4,22,3,18,17,1,2,23,10,19,9,13],
  [4,5,11,8,13,2,19,23,17,15,12,14,10,6,22,9,7,21,1,18,3,16,20],
  [9,18,6,13,4,5,8,19,12,14,2,11,15,21,20,7,3,10,23,1,16,17,22],
  [9,13,8,5,6,7,1,23,11,22,12,15,14,16,3,21,4,20,2,19,17,18,10],
  [12,4,6,9,11,17,2,1,8,5,20,15,3,10,14,22,19,16,21,23,18,7,13],
  [6,17,5,3,7,8,16,15,23,13,12,20,4,11,14,18,9,1,10,22,2,21,19]] := by decide +kernel

theorem infLoop_ok : infLoopL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

def infLoop (j : Fin 7) : P23 := permAt infLoopL infLoop_ok j

@[codes] theorem code_infLoop (j : Fin 7) : code (infLoop j) = (infLoopL.getD j idPair).1 :=
  code_permAt _ _ _
@[codes] theorem code_infLoop_inv (j : Fin 7) :
    code (infLoop j)⁻¹ = (infLoopL.getD j idPair).2 := code_permAt_inv _ _ _

def relabelL : List Pair := [
  (22924258149331298294495396329238646, 874881565420147553964246104584807),
  (5246352349958908982744321998629967, 21483123024564070757261183312594604),
  (27528838337716938857300489196215681, 16494850873489043641264550841891849),
  (11968154971042266176272487096342159, 23448419216632098965318860239158928),
  (4076212660362802686264421502855584, 16240054022999170564655624899741888),
  (13576089842927925697602345440096783, 24201006359705491549191869590311466),
  (421068555947350686652083195296337, 4272261069594410930435472025141750)]

theorem relabel_ok : relabelL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

def relabel (j : Fin 7) : P23 := permAt relabelL relabel_ok j

@[codes] theorem code_relabel (j : Fin 7) : code (relabel j) = (relabelL.getD j idPair).1 :=
  code_permAt _ _ _
@[codes] theorem code_relabel_inv (j : Fin 7) :
    code (relabel j)⁻¹ = (relabelL.getD j idPair).2 := code_permAt_inv _ _ _

def row : Fin 7 ≃ Fin 7 where
  toFun j := ![2, 6, 4, 3, 5, 1, 0] j
  invFun j := ![6, 5, 0, 3, 2, 4, 1] j
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

/-- The zero loop is inverted on the independently normalized degree-one map.
The final entry is determined by the product-one convention. -/
def y (j : Fin 7) := if j = 5 then (zeroLoop j)⁻¹ else zeroLoop j
def z (j : Fin 7) := (oneLoop j * y j)⁻¹

theorem raw_product (j : Fin 7) : oneLoop j * zeroLoop j * infLoop j = 1 := by
  fin_cases j <;> by_codes

theorem sextic_z {j : Fin 7} (hj : j ≠ 5) : z j = infLoop j := by
  rw [z, y, ite_eq_right hj]
  exact (inv_eq_of_mul_eq_one_right (raw_product j))

theorem first (j : Fin 7) : relabel j * oneLoop j * (relabel j)⁻¹ = g₁ := by
  fin_cases j <;> by_codes

theorem second (j : Fin 7) : relabel j * y j * (relabel j)⁻¹ = b (row j) := by
  by_cases e : j = 5
  · rw [y,ite_eq_left e,e]; by_codes
  · rw [y,ite_eq_right e]
    fin_cases j <;> first | contradiction | by_codes

theorem third (j : Fin 7) : relabel j * z j * (relabel j)⁻¹ = c (row j) := by
  calc
    _ = (relabel j * oneLoop j * (relabel j)⁻¹ * (relabel j * y j * (relabel j)⁻¹))⁻¹ := by
      unfold z
      group
    _ = _ := by rw [first,second]; exact inv_eq_of_mul_eq_one_right (g₁_mul_b_mul_c _)

/-- Actual relabelled entries, now in the given copy of M₂₃. -/
def triple (j : Fin 7) : Triple M23 :=
  ⟨⟨relabel j * oneLoop j * (relabel j)⁻¹, by rw [first]; exact G₁.property⟩,
   ⟨relabel j * y j * (relabel j)⁻¹, by rw [second]; exact b_mem _⟩,
   ⟨relabel j * z j * (relabel j)⁻¹, by rw [third]; exact c_mem _⟩⟩

theorem match_row (j : Fin 7) : triple j = T (row j) :=
  Triple.ext (Subtype.ext (first j)) (Subtype.ext (second j)) (Subtype.ext (third j))

def point (j : Fin 7) : Points :=
  ⟨cls (triple j), ⟨triple j, by rw [match_row]; exact T_mem _, rfl⟩⟩

theorem point_row (j : Fin 7) : (point j).val = cls (T (row j)) :=
  congrArg cls (match_row j)

theorem bijection : Function.Bijective point := by
  constructor
  · intro j k eq
    have he := congrArg Subtype.val eq
    rw [point_row,point_row] at he
    exact row.injective (cls_T_injective he)
  · rintro ⟨p,hp⟩
    rw [NiIn_eq] at hp
    obtain ⟨j,rfl⟩ := hp
    refine ⟨row.symm j,Subtype.ext ?_⟩
    rw [point_row,row.apply_symm_apply]

def records : Fin 7 ≃ Points := Equiv.ofBijective point bijection

theorem degree_one : (records 5).val = cls THJ := by
  exact (point_row 5).trans proposition_5_1.symm

/-- The relabelling is an S₂₃ permutation. Any other relabelling into the
same M₂₃ changes the triple by an element of M₂₃ itself. -/
theorem independent (j : Fin 7) (h : P23) (t : Triple M23)
    (ha : h * oneLoop j * h⁻¹ = t.a)
    (hb : h * y j * h⁻¹ = t.b)
    (hc : h * z j * h⁻¹ = t.c) : (records j).val = cls t := by
  let d := h * (relabel j)⁻¹
  have a : d * ((triple j).a : P23) * d⁻¹ = t.a := by
    rw [← ha]
    change d * (relabel j * oneLoop j * (relabel j)⁻¹) * d⁻¹ = _
    unfold d
    group
  have e : d * ((triple j).b : P23) * d⁻¹ = t.b := by
    rw [← hb]
    change d * (relabel j * y j * (relabel j)⁻¹) * d⁻¹ = _
    unfold d
    group
  have f : d * ((triple j).c : P23) * d⁻¹ = t.c := by
    rw [← hc]
    change d * (relabel j * z j * (relabel j)⁻¹) * d⁻¹ = _
    unfold d
    group
  have hd : d ∈ M23 := by
    have gen : Subgroup.closure {(triple j).a, (triple j).b, (triple j).c} = ⊤ := by
      rw [match_row]
      exact (T_mem _).2.2.2.2
    have sub : (⊤ : Subgroup M23) ≤
        (M23.comap (MulAut.conj d).toMonoidHom).comap M23.subtype := by
      rw [← gen,Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · change d * ((triple j).a : P23) * d⁻¹ ∈ M23
        rw [a]; exact t.a.property
      · change d * ((triple j).b : P23) * d⁻¹ ∈ M23
        rw [e]; exact t.b.property
      · change d * ((triple j).c : P23) * d⁻¹ ∈ M23
        rw [f]; exact t.c.property
    rw [← normalizer_M23,Subgroup.mem_normalizer_iff_conj_image_eq]
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨g,hg,rfl⟩
      exact sub (show (⟨g,hg⟩ : M23) ∈ (⊤ : Subgroup M23) from trivial)
    · rw [Set.ncard_image_of_injective _ (MulAut.conj d).injective]
    · exact Set.toFinite _
  change cls (triple j) = cls t
  exact cls_eq_iff.mpr ⟨⟨d,hd⟩, Triple.ext (Subtype.ext a) (Subtype.ext e) (Subtype.ext f)⟩

/-- Even swapping the last two raw degree-one endpoints via the braid Q₂
gives the same row. This check uses the recorded infinity permutation directly. -/
theorem degree_one_braid :
    let h := hκ 1 * relabel 5
    h * oneLoop 5 * h⁻¹ = g₁ ∧
    h * (zeroLoop 5 * infLoop 5 * (zeroLoop 5)⁻¹) * h⁻¹ = b 1 ∧
    h * zeroLoop 5 * h⁻¹ = c 1 := by
  dsimp only [mul_inv_rev]
  refine ⟨?_,?_,?_⟩ <;> by_codes

end M23Audit.Branch
