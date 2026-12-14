import Lean
import scripts.TheoremHistory

/-! The `lake test` driver. Lake builds the libraries first. Read the same source
directories as their globs so that stale oleans cannot enter the audit. -/

open Lean

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def projectModules : IO (Array Name) := do
  let mut modules := #[`ILeanSafeAutonomyCBF]
  for root in [`ILeanSafeAutonomyCBF, `Examples, `Tests] do
    let names ← IO.mkRef #[]
    forEachModuleInDir root.toString fun name => names.modify (·.push (root ++ name))
    let group := (← names.get).qsort Name.lt
    IO.println s!"{root}: {group.size} submodules"
    modules := modules ++ group
  return modules

private def indexFile := "docs/TheoremIndex.md"

/-- Each level-three heading introduces one theorem. The other headings are for navigation. -/
private def readIndex : IO (Std.HashMap String (String × String)) := do
  let doc := (← IO.FS.readFile indexFile).replace "\r\n" "\n"
  let mut ids : Std.HashSet String := {}
  let mut entries : Std.HashMap String (String × String) := {}
  for block in (doc.splitOn "\n### ").drop 1 do
    let title :: rows := block.splitOn "\n" | throw <| IO.userError "Missing index heading"
    let [id, label] := title.splitOn " · "
      | throw <| IO.userError s!"{indexFile}: invalid heading '{title}'"
    let [topic, number] := id.splitOn "-"
      | throw <| IO.userError s!"{indexFile}: invalid ID {id}"
    unless !topic.isEmpty && topic.toList.all Char.isUpper &&
        number.length >= 3 && number.toList.all Char.isDigit && !label.trimAscii.isEmpty do
      throw <| IO.userError s!"{indexFile}: expected a heading like CBF-001 · 中文名称"
    if ids.contains id then throw <| IO.userError s!"{indexFile}: duplicate ID {id}"
    ids := ids.insert id
    unless doc.contains s!"<a id=\"{id.toLower}\"></a>\n\n### {title}\n" do
      throw <| IO.userError s!"{indexFile}: missing anchor for {id}"
    for field in ["英文名称", "来源", "数学假设", "数学结论", "适用限制", "验证状态"] do
      let start := s!"| {field} | "
      let [row] := rows.filter (·.startsWith start)
        | throw <| IO.userError s!"{indexFile}: {id} needs exactly one {field} row"
      if (row.drop start.length).dropEnd 1 |>.trimAscii |>.isEmpty then
        throw <| IO.userError s!"{indexFile}: empty {field} for {id}"
    let [row] := rows.filter (·.startsWith "| Lean 声明 | ")
      | throw <| IO.userError s!"{indexFile}: {id} needs exactly one Lean declaration"
    let [_, name, _] := row.splitOn "`"
      | throw <| IO.userError s!"{indexFile}: {id} needs a linked full declaration name"
    if entries.contains name then throw <| IO.userError s!"{indexFile}: duplicate theorem {name}"
    entries := entries.insert name (id, row)
  return entries

/-- Reproduce a downstream module's import. The audit environment also imports
tests and private data, so it cannot establish public visibility by itself. -/
private def checkRoot (names : Array Name) : IO Unit := do
  let root ← importModules #[{ module := `ILeanSafeAutonomyCBF }] {} (level := .exported)
  let missing := names.filter (!root.contains ·)
  unless missing.isEmpty do
    throw <| IO.userError s!"Not exported by ILeanSafeAutonomyCBF: {missing}"
  IO.println s!"Public API passed: {names.size} indexed declarations visible from the root."

/-- Check both directions against Lean's source metadata, including declaration line numbers. -/
private def checkIndex (modules : Array Name) : CoreM Unit := do
  let env ← getEnv
  let entries ← readIndex
  let mut remaining := entries
  let mut names := #[]
  let mut current : TheoremHistory.Catalog := {}
  let mut errors := #[]
  for mod in modules do
    unless (`ILeanSafeAutonomyCBF).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module: {mod}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let n := decl.name
      unless decl.isTheorem && !isPrivateName n && !env.isProjectionFn n do continue
      if ← isAutoDeclOrPrivate_Internal n then continue
      let some ranges ← findDeclarationRanges? n
        | throwError "No declaration range for {n}"
      let path := mod.toString.replace "." "/"
      let link := s!"[`{n}`](../{path}.lean#L{ranges.selectionRange.pos.line})"
      let expected := s!"| Lean 声明 | {link} |"
      if let some (id, row) := remaining[n.toString]? then
        unless row == expected do errors := errors.push s!"Outdated {id}, expected: {expected}"
        current := current.insert id ⟨n.toString, toString (hash (reprStr decl.type))⟩
      else
        errors := errors.push s!"Missing or outdated entry, expected: {expected}"
      remaining := remaining.erase n.toString
      names := names.push n
  for name in remaining.keys do
    errors := errors.push s!"Not a public library theorem: {name}"
  if !errors.isEmpty then
    throwError "{indexFile}:\n{String.intercalate "\n" errors.toList}"
  IO.println s!"Theorem index passed: {entries.size} public theorems and lemmas."
  checkRoot names
  TheoremHistory.check current

private def audit (modules : Array Name) : CoreM Unit := do
  let env ← getEnv
  let mut declarations := 0
  let mut failures : Nat := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing module: {mod}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let unexpected := (← collectAxioms decl.name).filter (!allowed.contains ·)
      if !unexpected.isEmpty then
        IO.eprintln s!"{mod}: {decl.name} depends on forbidden axioms: {unexpected}"
        failures := failures + 1
      declarations := declarations + 1
  if declarations == 0 then throwError "No declarations found for the axiom audit"
  if failures > 0 then throwError "Axiom audit failed for {failures} declarations"
  IO.println s!"Axiom audit passed: {modules.size} modules, {declarations} declarations (including generated)."
  checkIndex modules

/-- Load the private module data so that even file-local test theorems are checked.
The interpreter needs the initializer flag for Lean's imported axiom cache. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules ← projectModules
  enableInitializersExecution
  let env ← importModules (modules.map fun m => { module := m }) {} (loadExts := true)
  (audit modules).toIO' { fileName := "CheckAxioms", fileMap := default } { env }
