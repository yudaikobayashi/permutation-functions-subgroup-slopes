/-
Prints the modules outside Lean core / Mathlib (and Mathlib's dependencies) that contain a
declaration on which the given theorems depend (transitively, through types and proof terms),
with the number of such declarations.     usage: lake env lean tools/DeclModules.lean
-/
import IndexK.Theorems
open Lean Elab Command

def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
  return seen

run_cmd do
  let env ← getEnv
  let roots := #[``IndexK.Weil.weilPoly, ``IndexK.theorem1', ``IndexK.theorem3', ``IndexK.theorem2,
    ``IndexK.theorem3_small, ``IndexK.propK2, ``IndexK.propK3]
  let seen := reach env roots
  let mut cnt : Std.HashMap Name Nat := {}
  let mut missing := 0
  let mut axioms : Array Name := #[]
  for c in seen do
    match env.find? c with
    | none => missing := missing + 1
    | some ci =>
      if ci matches .axiomInfo _ then axioms := axioms.push c
      match env.getModuleIdxFor? c with
      | some i => let m := env.header.moduleNames[i.toNat]!; cnt := cnt.insert m (cnt.getD m 0 + 1)
      | none => pure ()
  let ext := cnt.toArray.filter (fun (m, _) => !(#[`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq,
    `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli].contains m.getRoot))
  let ext := ext.qsort (fun a b => a.1.toString < b.1.toString)
  logInfo m!"constants reached: {seen.size}; not found: {missing}; axioms: {axioms}"
  for (m, n) in ext do IO.println s!"{m} {n}"
