import Std

/-! Render the README roadmap from docs/BookMap.md with the project's Lean toolchain. -/

private structure Stage where
  id : String
  title : String
  source : String
  total : Nat
  done : Nat
  nextTask : Option String

private def checkEvidence (line : String) : IO Unit := do
  let mut found := false
  for part in (line.splitOn "](../").drop 1 do
    let path := (part.takeWhile (fun c => c != ')' && c != '#')).toString
    if path.endsWith ".lean" then
      unless ← (System.FilePath.mk path).pathExists do
        throw <| IO.userError s!"Missing Lean file: {path}"
      found := true
  unless found do
    throw <| IO.userError s!"Completed task needs a relative Lean source link: {line}"

private def readStages (doc : String) : IO (Array Stage) := do
  let mut stages := #[]
  for part in (doc.splitOn "\n### ").drop 1 do
    let heading :: lines := part.splitOn "\n" | throw <| IO.userError "Missing heading"
    let [id, title, source] := heading.splitOn " · "
      | throw <| IO.userError s!"Invalid roadmap heading: {heading}"
    if stages.any (fun (s : Stage) => s.id == id) ||
        !doc.contains s!"<a id=\"step-{id}\"></a>" then
      throw <| IO.userError s!"Duplicate stage or missing anchor: {id}"
    let mut done := 0
    let mut total := 0
    let mut nextTask := none
    for line in lines do
      if line.startsWith "- [x] " then
        checkEvidence line
        done := done + 1
      else if line.startsWith "- [ ] " then
        if nextTask.isNone then
          nextTask := some ((line.drop 6).toString.replace "](../" "](")
      else if line.startsWith "- [" then
        throw <| IO.userError s!"Unrecognized task: {line}"
      else
        continue
      total := total + 1
    if total == 0 then throw <| IO.userError s!"No tasks in stage {id}"
    stages := stages.push { id, title, source, total, done, nextTask }
  if stages.isEmpty then throw <| IO.userError "Empty roadmap"
  return stages

private def render (stages : Array Stage) : String := Id.run do
  let finished := (stages.filter (fun s => s.done == s.total)).size
  let next := stages.find? (·.nextTask.isSome)
  let mut lines := #[s!"**已完成 {finished} / {stages.size} 项**　每项对应表中一行，按验收清单计数。"]
  if let some stage := next then
    let link := s!"[第 {stage.id} 项 · {stage.title}](docs/BookMap.md#step-{stage.id})"
    lines := lines.push s!"**下一步**　{link}　{stage.nextTask.getD ""}"
  lines := lines.push "| 阶段 | 理论内容 | 对应原书 | 当前进度 |\n| --- | --- | --- | --- |"
  let mut rows := #[]
  for s in stages do
    let count := s!"{s.done}/{s.total}"
    let status :=
      if s.done == s.total then
        if s.source.startsWith "定理" then "✅ 已证明"
        else if s.source.startsWith "定义" then "✅ 已形式化"
        else "✅ 已完成"
      else if s.done > 0 then s!"🟡 进行中 {count}"
      else if next.any (·.id == s.id) then s!"▶️ 下一步 {count}"
      else s!"待开展 {count}"
    rows := rows.push s!"| {s.id} | [{s.title}](docs/BookMap.md#step-{s.id}) | {s.source} | {status} |"
  return String.intercalate "\n\n" lines.toList ++ "\n" ++ String.intercalate "\n" rows.toList

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do
    throw <| IO.userError "Usage: lean --run scripts/Roadmap.lean [--check]"
  let doc := (← IO.FS.readFile "docs/BookMap.md").replace "\r\n" "\n"
  let table := render (← readStages doc)
  let readme ← IO.FS.readFile "README.md"
  let start := "<!-- roadmap:start -->"
  let stop := "<!-- roadmap:end -->"
  let [before, rest] := readme.splitOn start | throw <| IO.userError "Invalid roadmap:start"
  let [_, after] := rest.splitOn stop | throw <| IO.userError "Invalid roadmap:end"
  let newline := if readme.contains "\r\n" then "\r\n" else "\n"
  let block := String.intercalate newline [start, "", table.replace "\n" newline, "", stop]
  let updated := before ++ block ++ after
  if readme != updated then
    if args == ["--check"] then
      throw <| IO.userError "README roadmap is stale. Run lean --run scripts/Roadmap.lean"
    IO.FS.writeFile "README.md" updated
  IO.println (table.splitOn "\n\n|").head!
