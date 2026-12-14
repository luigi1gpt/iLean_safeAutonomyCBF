import Std

/-! Replay the append-only theorem registry. Only the proof statement is
fingerprinted. Human review is still required when a definition changes. -/

namespace TheoremHistory

def path := "docs/TheoremHistory.tsv"

structure Entry where
  name : String
  fingerprint : String
  deriving BEq, Repr

abbrev Catalog := Std.HashMap String Entry

private def header := "version\tid\taction\tdeclaration\ttypeHash\treason"

def replay (text : String) : Except String Catalog := do
  let first :: rows := text.trimAsciiEnd.toString.splitOn "\n" | throw "Missing history header"
  unless first == header do throw s!"Expected TSV header: {header}"
  let mut live : Catalog := {}
  let mut retired : Std.HashSet String := {}
  let mut owners : Std.HashMap String String := {}
  for row in rows do
    let [version, id, action, name, fp, reason] := row.splitOn "\t"
      | throw s!"Malformed history row: {row}"
    if [version, id, name, reason].any (·.trimAscii.isEmpty) || fp.toNat?.isNone then
      throw s!"Incomplete history row: {row}"
    if retired.contains id then throw s!"Retired theorem ID: {id}"
    if let some owner := owners[name]? then
      unless owner == id do throw s!"{name} already belongs to {owner}, not {id}"
    let next : Entry := ⟨name, fp⟩
    match action, live[id]? with
    | "add", none => pure ()
    | "rename", some old =>
      unless old.fingerprint == fp && old.name != name do
        throw s!"{id}: rename must preserve the statement and change the name"
    | "revise", some old =>
      unless old.name == name do throw s!"{id}: revise must preserve the name"
    | "retire", some old =>
      unless old == next do throw s!"{id}: retire must match the last live entry"
      retired := retired.insert id
      live := live.erase id
      continue
    | _, _ => throw s!"Invalid history transition: {row}"
    owners := owners.insert name id
    live := live.insert id next
  return live

-- Regression cases for the event log. Retired IDs and historical names stay reserved.
private def sample := header ++ "\nv1\tT-001\tadd\tA\t10\tinitial"
private def renamed := sample ++ "\nv2\tT-001\trename\tB\t10\tmove"
private def revised := renamed ++ "\nv3\tT-001\trevise\tB\t11\tnew hypothesis"
private def retired := revised ++ "\nv4\tT-001\tretire\tB\t11\tmerged"

#guard ((replay revised).toOption.bind (·["T-001"]?)) == some ⟨"B", "11"⟩
#guard ((replay retired).toOption.map (·.size)) == some 0
#guard !(replay (sample ++ "\nv2\tT-001\tadd\tB\t20\tduplicate")).isOk
#guard !(replay (sample ++ "\nv2\tT-001\trename\tB\t11\tchanged type")).isOk
#guard !(replay (sample ++ "\nv2\tT-001\trevise\tB\t10\tchanged name")).isOk
#guard !(replay (renamed ++ "\nv3\tT-002\tadd\tA\t10\treuse old name")).isOk
#guard !(replay (retired ++ "\nv5\tT-001\tadd\tC\t30\treuse old ID")).isOk

private def git (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := "git", args }
  unless result.exitCode == 0 do throw <| IO.userError result.stderr
  return result.stdout.replace "\r\n" "\n"

-- Compare whole rows even if the previous revision lacks a trailing newline.
private def extendsHistory (old text : String) : Bool :=
  (text ++ "\n").startsWith (if old.endsWith "\n" then old else old ++ "\n")

#guard extendsHistory sample renamed
#guard !extendsHistory sample (sample ++ " changed")
#guard !extendsHistory renamed sample

/-- An exported source archive can still be checked without Git. -/
private def checkPrefix (text : String) : IO Unit := do
  unless ← System.FilePath.pathExists ".git" do return
  let mut refs := #["HEAD"]
  if let some base ← IO.getEnv "CBF_HISTORY_BASE" then
    if !base.isEmpty && !base.toList.all (· == '0') then
      unless base.length == 40 && base.toList.all Char.isHexDigit do
        throw <| IO.userError "Invalid CBF_HISTORY_BASE commit"
      refs := refs.push base
  let tags ← git #["tag", "--merged", "HEAD", "--list", "v[0-9]*", "--sort=-version:refname"]
  if let some tag := tags.splitOn "\n" |>.head? then
    if !tag.isEmpty then refs := refs.push s!"refs/tags/{tag}"
  for ref in refs do
    -- Earlier commits can predate the creation of the registry.
    if (← git #["ls-tree", "--name-only", ref, "--", path]).trimAscii.isEmpty then continue
    let old ← git #["show", s!"{ref}:{path}"]
    unless extendsHistory old text do
      throw <| IO.userError s!"{path}: history in {ref} is append-only"

def check (current : Catalog) : IO Unit := do
  let text := (← IO.FS.readFile path).replace "\r\n" "\n"
  checkPrefix text
  let live ← match replay text with
    | .ok catalog => pure catalog
    | .error msg => throw <| IO.userError s!"{path}: {msg}"
  let mut failures := #[]
  for (id, e) in current do
    unless live[id]? == some e do
      failures := failures.push s!"{id}: compiled {e.name}, typeHash={e.fingerprint}, check add/rename/revise"
  for id in live.keys do
    unless current.contains id do failures := failures.push s!"{id}: missing from index, check retire"
  unless failures.isEmpty do
    throw <| IO.userError s!"{path}:\n{String.intercalate "\n" failures.toList}"
  IO.println s!"Theorem history passed: {live.size} active IDs."

end TheoremHistory
