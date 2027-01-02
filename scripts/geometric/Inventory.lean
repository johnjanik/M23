import M23
import Lean

/-!
Run from the lean/ project directory with `lake env lean ../scripts/geometric/Inventory.lean`.
M23AUDIT records contain the theorem tests. M23AX covers all declarations.
A negative search result never certifies joint satisfiability.
-/
open Lean Meta

private def checkContext (ty : Expr) : MetaM (Nat × Nat × String) := do
  forallTelescope ty fun xs _ => do
    let mut numProps := 0
    for x in xs do
      if ← isProp (← inferType x) then numProps := numProps + 1
    if xs.isEmpty then return (0, 0, "closed")
    let g ← mkFreshExprMVar (mkConst ``False)
    let found ← g.mvarId!.contradictionCore {useDecide := false, searchFuel := 8}
    return (xs.size, numProps, if found then "candidate" else "no-hit")

set_option maxHeartbeats 0 in
set_option maxRecDepth 384 in
run_meta do
  let yes ← checkContext (← inferType (mkConst ``absurd [Level.zero]))
  unless yes.2.2 == "candidate" do throwError "positive control failed"
  let no ← checkContext (← inferType (mkConst ``Nat.le_refl))
  unless no.2.2 == "no-hit" do throwError "negative control failed"
  let env ← getEnv
  IO.println "M23AUDIT\tmodule\tline\tname\tbinders\tprop_binders\tcontradiction\taxioms"
  -- Two imported modules can list the same generated equation lemma.
  -- Count each declaration in the merged environment once.
  let mut seen : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`M23).isPrefixOf m || (`M23Native).isPrefixOf m do continue
    for n in data.constNames do
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | continue
      let ax := String.intercalate "," ((← collectAxioms n).toList.map toString)
      let kind := match info with
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .axiomInfo _ => "axiom"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quot"
      IO.println s!"M23AX\t{m}\t{kind}\t{n}\t{ax}"
      let .thmInfo v := info | continue
      let pos := ((← findDeclarationRanges? n).map (·.selectionRange.pos.line)).getD 0
      let (b,p,test) ← tryCatchRuntimeEx (withoutModifyingState <| withTransparency .instances <| checkContext v.type)
        (fun _ => tryCatchRuntimeEx (withoutModifyingState <| withTransparency .reducible do
          let (b,p,t) ← checkContext v.type
          pure (b,p,t ++ "-reducible")) (fun _ => pure (0,0,"error")))
      if test == "candidate" || test == "error" then
        IO.println s!"DETAIL {n} {← ppExpr v.type}"
      IO.println s!"M23AUDIT\t{m}\t{pos}\t{n}\t{b}\t{p}\t{test}\t{ax}"
