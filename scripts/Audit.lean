import TMO
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Diagnostic audit of the transitive axioms used by project declarations.

This standalone diagnostic deliberately uses legacy imports rather than `module`:
ordinary imports under the module system hide theorem bodies behind axiom-shaped
interfaces, whereas this audit also counts kernel theorem declarations. Theorem
counts include generated equation lemmas and are not authored result counts.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let source ← liftIO <| IO.FS.readFile "registry/results.json"
  let entries ← liftIO <| IO.ofExcept (Json.parse source >>= fun j => j.getArr?)
  for entry in entries do
    let status ← liftIO <| IO.ofExcept (entry.getObjValAs? String "status")
    if status == "open" then continue
    unless status == "closed" do throwError "Unexpected result status"
    let path ← liftIO <| IO.ofExcept (entry.getObjValAs? String "file")
    let short ← liftIO <| IO.ofExcept (entry.getObjValAs? String "theorem")
    let name := `TMO ++ short.toName
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    let some index := env.getModuleIdxFor? name | throwError "Missing module for {name}"
    unless env.header.moduleNames[index]! == (path.replace ".lean" "" |>.replace "/" ".").toName do
      throwError "Unexpected module for {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let inProjectModule := (env.getModuleIdxFor? name).any fun idx =>
      (`TMO).isPrefixOf env.header.moduleNames[idx]!
    if inProjectModule || (`TMO).isPrefixOf (privateToUserName name) ||
        (`ELU).isPrefixOf (privateToUserName name) then
      declarations := declarations + 1
      if let .thmInfo _ := info then
        theorems := theorems + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Axiom audit failed: {name} depends on {axiomName}"
  if theorems == 0 then
    throwError "Axiom audit found no TMO theorems; check the root imports."
  logInfo m!"Axiom audit passed for TMO and imported ELU declarations: {theorems} kernel theorem declarations (including generated equations); {declarations} declarations total."
