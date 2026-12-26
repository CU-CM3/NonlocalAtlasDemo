/-!
# Inspect all declarations in the compiled modules.

This fragment is appended to explicit "import all" lines for the local modules
by scripts/audit.mjs. It is outside the mathematical library and contributes
no lemmas. Every transitive axiom list is computed by Lean. The unstaged
work file includes internal constants so the client can trace real uses of
library theorems through intermediate proof terms.
-/

open Lean

private def isProject (n : Name) : Bool :=
  `NonLocalLib == n.getRoot

private def kindOf (c : ConstantInfo) : String :=
  match c with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

-- The inspection command traverses all modules, including generated declarations.
-- This budget does not change the limits used to check the individual proofs.
set_option maxHeartbeats 48000000 in
run_cmd do
  let env ← getEnv
  -- A partition, when requested, keeps the entire import environment intact.
  -- Every run visits the complete module list in the same order.
  let readArg : String → Nat → IO Nat := fun (key : String) (fallback : Nat) => do
    let some value ← IO.getEnv key | return fallback
    let some n := value.toNat? | throw <| IO.userError s!"Bad module limit for {key}"
    return n
  let lo ← readArg "NL_AUDIT_FIRST" 0
  let hi ← readArg "NL_AUDIT_PAST" env.header.moduleNames.size
  unless lo < hi do throwError "Empty inspection range"
  let mut rows : Array Json := #[]
  let mut modules : Array Json := #[]
  let mut external : NameSet := {}
  let mut generated : NameMap ConstantInfo := {}
  let mut repeats : Nat := 0
  let progress := fun (n k : Nat) => IO.FS.writeFile ".scratch/inspection-progress.txt"
    s!"{n} modules, {k} declarations\n"
  progress lo 0
  -- Only names present in the current partition can require cross-partition
  -- duplicate checks. Do not load positions for every earlier declaration.
  let mut currentNames : NameSet := {}
  if lo > 0 then
    let mut i := 0
    for idx in [:env.header.moduleNames.size] do
      unless isProject env.header.moduleNames[idx]! do continue
      if i >= hi then break
      if i >= lo then
        for c in env.header.moduleData[idx]!.constants do
          currentNames := currentNames.insert c.name
      i := i + 1
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    unless isProject modName do continue
    if modules.size >= lo && modules.size < hi && modules.size % 10 == 0 then progress modules.size rows.size
    let position := modules.size
    let md := env.header.moduleData[idx]!
    modules := modules.push <| Json.mkObj [
      ("name", toJson modName.toString),
      ("imports", toJson (md.imports.map (·.module.toString)))]
    if position >= hi then continue
    for c in md.constants do
      let n := c.name
      -- Duplicate equations can straddle two partitions. Rebuild exactly
      -- the same first-seen map from all preceding modules before the cut.
      if position < lo then
        unless currentNames.contains n do continue
        if (← findDeclarationRanges? n).isNone && (generated.find? n).isNone then
          generated := generated.insert n c
        continue
      let kind := kindOf c
      let axs ← collectAxioms n
      for a in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {n} from {modName}"
      if kind == "axiom" then throwError "Local axiom: {n}"
      if kind == "theorem" && (c.value? true).isNone then
        throwError "Proof term missing for {n}"
      let mut deps : NameSet := {}
      for ref in c.getUsedConstantsAsSet do
        let some mi := env.getModuleIdxFor? ref | continue
        let depModule := env.header.moduleNames[mi]!
        if isProject depModule then deps := deps.insert ref
        if depModule.getRoot == `Mathlib then external := external.insert depModule
      let pos ← findDeclarationRanges? n
      -- Lean can emit the very same generated equation theorem in two
      -- consumers. Both copies were audited above. Accept a repeat only
      -- without a source range and with identical type and proof term.
      if pos.isNone then
        if let some first := generated.find? n then
          unless first.type == c.type && first.value? true == c.value? true &&
              kindOf first == "theorem" && kind == "theorem" do
            throwError "Conflicting generated declarations for {n}"
          repeats := repeats + 1
          continue
        generated := generated.insert n c
      let loc := pos.map fun r => #[r.range.pos.line, r.range.endPos.line]
      let pub := !isPrivateName n && !n.isInternal
      -- Section variables and "include" binders need not appear in the
      -- original source range. Print the type Lean actually checked.
      let mut signature := ""
      if pub && pos.isSome then
        -- Only render public types in the public namespace. The complete
        -- environment above is still used for every proof term, dependency,
        -- source range, axiom and comparison of generated declarations.
        let fmt ← Lean.Elab.Command.liftTermElabM <| withExporting (Meta.ppExpr c.type)
        signature := fmt.pretty 90
        if signature.trimAscii.isEmpty || signature.contains "failed to pretty print expression" then
          throwError "Unable to print the public signature of {n}"
      rows := rows.push <| Json.mkObj [
        ("name", toJson n.toString), ("module", toJson modName.toString),
        ("kind", toJson kind), ("public", toJson pub), ("lines", toJson loc),
        ("signature", toJson signature),
        ("axioms", toJson (axs.map (·.toString))),
        ("requires", toJson ((deps.toArray.qsort Name.lt).map (·.toString)))]
  progress (min hi modules.size) rows.size
  let report := Json.mkObj [
    ("first", toJson lo), ("past", toJson (min hi modules.size)),
    ("repeats", toJson repeats),
    ("lean", toJson Lean.versionString), ("leanCommit", toJson Lean.githash),
    ("modules", toJson modules), ("declarations", toJson rows),
    ("mathlib", toJson ((external.toArray.qsort Name.lt).map (·.toString)))]
  IO.FS.writeFile ".scratch/constants.json" report.compress
  logInfo m!"Lean inspected {rows.size} declaration records, {repeats} identical generated repeats from project module {lo} to {min hi modules.size}."
