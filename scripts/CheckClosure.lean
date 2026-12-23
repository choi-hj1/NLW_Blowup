module

import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Util.Path

/-!
# Audit the kernel dependency closure of an imported project

Run with `lake env lean --run scripts/CheckClosure.lean NLW`. The audit starts
from every declaration in the named module and its imported submodules,
including private and generated declarations. It visits their shared kernel
dependency closure once and reads no dependency summaries from extensions.
-/

public section

open Lean

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Check the union of the dependency closures of all declarations in the selected modules. -/
private def audit (root : Name) (env : Environment) : IO UInt32 := do
  let header := env.header
  let mut moduleCount := 0
  let mut pending : Array Name := #[]
  for (mod, idx) in header.moduleNames.toList.zipIdx do
    if !root.isPrefixOf mod then continue
    let some data := header.moduleData[idx]?
      | throw <| IO.userError s!"Missing private data for module {mod}"
    moduleCount := moduleCount + 1
    pending := pending ++ data.constNames
  let declarationCount := pending.size
  if moduleCount == 0 || declarationCount == 0 then
    throw <| IO.userError s!"Found {declarationCount} declarations across {moduleCount} modules for {root}"

  let kernel := (env.setExporting false).checked.get
  let mut visited : Std.HashSet Name := {}
  let mut badAxioms : Array Name := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    let some info := kernel.find? name
      | throw <| IO.userError s!"Reachable constant {name} is missing from the checked kernel environment"
    visited := visited.insert name

    -- Match the dependency edges used by Lean.Util.CollectAxioms.
    if let .quotInfo _ := info then continue
    pending := pending ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
    match info with
    | .inductInfo val => pending := pending ++ val.ctors.toArray
    | .axiomInfo _ =>
      unless allowedAxioms.contains name do
        badAxioms := badAxioms.push name
    | _ => pure ()

  IO.println s!"Checked {declarationCount} declarations across {moduleCount} project modules."
  IO.println s!"Total reachable constants: {visited.size}."
  for name in badAxioms.qsort Name.lt do
    IO.eprintln s!"Unexpected axiom: {name}"
  IO.println s!"Unexpected axioms: {badAxioms.size}."
  return if badAxioms.isEmpty then 0 else 1

/-- Load the requested module with private kernel data and run the closure audit. -/
def main (args : List String) : IO UInt32 := do
  let [moduleName] := args
    | IO.eprintln "Usage: lake env lean --run scripts/CheckClosure.lean MODULE"; return 2
  try
    initSearchPath (← getBuildDir)
    let root := moduleName.toName
    let env ← importModules #[{ module := root }] {} (loadExts := false) (level := .private)
    audit root env
  catch err =>
    IO.eprintln s!"Axiom closure audit failed: {err}"
    return 1
