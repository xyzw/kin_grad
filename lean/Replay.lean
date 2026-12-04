import Lean.Replay

/-! Check the compiled project using Lean's kernel replay. External dependencies
are loaded once. Local modules are replayed in dependency order. -/

open Lean

private def readData (modName : Name) : IO ModuleData := do
  let path ← findOLean modName
  let paths := #[path, OLeanLevel.server.adjustFileName path,
    OLeanLevel.private.adjustFileName path]
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw <| IO.userError s!"Missing data for {modName}"
  return data

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let sources := #[⟨"Kin.lean"⟩] ++ (← (⟨"Kin"⟩ : System.FilePath).walkDir)
  let mut dependencies : NameSet := {}
  let mut pending : Array (Name × ModuleData) := #[]
  for path in sources do
    unless path.extension == some "lean" do continue
    let modName := (path.withExtension "").components.foldl Name.str Name.anonymous
    let data ← readData modName
    pending := pending.push (modName, data)
    for imp in data.imports do
      unless (`Kin).isPrefixOf imp.module do
        dependencies := dependencies.insert imp.module
  let imports := dependencies.toArray.map fun mod => ({ module := mod } : Import)
  let base ← importModules imports {} (level := .exported)
  if base.header.moduleNames.any ((`Kin).isPrefixOf ·) then
    throw <| IO.userError "A project module was already present in the base environment"
  let mut env := base.toKernelEnv
  let mut checked : NameSet := {}
  let mut replayed : Nat := 0
  let mut skipped : NameSet := {}
  while !pending.isEmpty do
    let mut later := #[]
    for (modName, data) in pending do
      if data.imports.any (fun imp => (`Kin).isPrefixOf imp.module && !checked.contains imp.module) then
        later := later.push (modName, data)
        continue
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped.insert ci.name
        else if (env.find? ci.name).isNone then
          batch := batch.insert ci.name ci
      IO.println s!"Checking {modName} ({batch.size} declarations)"
      (← IO.getStdout).flush
      env ← env.replay batch
      replayed := replayed + batch.size
      checked := checked.insert modName
    if later.size == pending.size then throw <| IO.userError "Unresolved project imports"
    pending := later
  IO.println s!"Replayed {replayed} declarations. Compiler declarations skipped by kernel replay: {skipped.toList}"
