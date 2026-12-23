import LeanChecker

/-! Check the modules named in the UTF-8 file at `NLW_REPLAY_LIST`, one per line, again with the Lean
kernel. Each module is checked against its imports. The line `checked M` is written only after all
declarations of `M` have been accepted. `scripts/replay.sh` runs this file for the whole library. -/

/-- A component of a dotted module name in its ordinary identifier spelling. -/
private def isModuleComponent (component : String) : Bool :=
  match component.toList with
  | [] => false
  | first :: rest => Lean.isIdFirst first && rest.all Lean.isIdRest

#eval show IO Unit from do
  let some path ← IO.getEnv "NLW_REPLAY_LIST"
    | throw <| IO.userError "NLW_REPLAY_LIST must name a UTF-8 file"
  let contents ← IO.FS.readFile path
  let names := ((contents.splitOn "\n").map (·.trimAscii.copy)).filter (!·.isEmpty)
  if names.isEmpty then
    throw <| IO.userError s!"No modules listed in {path}"
  -- The dedicated task uses the output stream outside the evaluator's capture.
  let task ← IO.asTask (prio := .dedicated) do
    let progress ← IO.getStdout
    for name in names do
      let target := name.toName
      unless target.getRoot == `NLW && (name.splitOn ".").all isModuleComponent do
        throw <| IO.userError s!"Invalid module name in {path}: {name}"
      try
        replayFromImports target
      catch e =>
        throw <| IO.userError s!"Check failed for {name}: {e}"
      progress.putStrLn s!"checked {name}"
      progress.flush
  IO.ofExcept task.get
