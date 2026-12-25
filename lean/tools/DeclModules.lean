/-
Prints the modules outside Lean core / Mathlib (and Mathlib's dependencies) that contain a
declaration on which the given theorems depend (transitively, through types and proof terms),
with the number of such declarations; then (lines `DIRECT <kind> <name> <module>`) the external
declarations that are referred to directly by a declaration of `IndexK` among them; then
(lines `STATEMENT ...`) the modules of the constants that occur in the *statements* of the
final theorems: starting from the type of each theorem, a definition is followed through its
type and value, a theorem through its type only.
usage: lake env lean tools/DeclModules.lean
-/
import IndexK.Theorems
import IndexK.Curve.Theorems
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
    ``IndexK.theorem3_small, ``IndexK.propK2, ``IndexK.propK3, ``IndexK.curveCount, ``IndexK.curveBoundX,
    ``IndexK.theorem1_unconditional, ``IndexK.theorem3Fun_unconditional,
    ``IndexK.theorem3_unconditional]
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
  -- external declarations used directly by declarations of `IndexK`
  let core := #[`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq,
    `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]
  let modOf (c : Name) : Option Name :=
    (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let mut direct : NameSet := {}
  for c in seen do
    if (modOf c).map (·.getRoot) == some `IndexK then
      if let some ci := env.find? c then
        for d in ci.getUsedConstantsAsSet do
          if let some m := modOf d then
            if m.getRoot != `IndexK && !core.contains m.getRoot then direct := direct.insert d
  let arr := direct.toArray.qsort (fun a b => a.toString < b.toString)
  for d in arr do
    let kind := match env.find? d with
      | some (.thmInfo _) => "theorem"
      | some (.defnInfo _) => "def"
      | some (.inductInfo _) => "inductive"
      | some (.ctorInfo _) => "constructor"
      | some (.recInfo _) => "recursor"
      | some (.axiomInfo _) => "AXIOM"
      | some (.opaqueInfo _) => "opaque"
      | some (.quotInfo _) => "quot"
      | none => "?"
    IO.println s!"DIRECT {kind} {d} {(modOf d).getD .anonymous}"
  -- the constants on which the statements (not the proofs) depend
  let finals := #[``IndexK.theorem1_unconditional, ``IndexK.theorem3Fun_unconditional,
    ``IndexK.theorem3_unconditional, ``IndexK.theorem2, ``IndexK.theorem3_small, ``IndexK.propK2,
    ``IndexK.propK3]
  let mut sseen : NameSet := {}
  let mut stodo : Array Name := #[]
  for t in finals do
    if let some ci := env.find? t then
      for d in ci.type.getUsedConstantsAsSet do stodo := stodo.push d
  while !stodo.isEmpty do
    let c := stodo.back!
    stodo := stodo.pop
    if sseen.contains c then continue
    sseen := sseen.insert c
    if let some ci := env.find? c then
      let used := match ci with
        | .thmInfo _ => ci.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      for d in used do
        if !sseen.contains d then stodo := stodo.push d
  let mut scnt : Std.HashMap Name Nat := {}
  let mut sext : Array Name := #[]
  for c in sseen do
    if let some m := modOf c then
      let r := m.getRoot
      let key := if r == `IndexK then m else r
      scnt := scnt.insert key (scnt.getD key 0 + 1)
      if r != `IndexK && !core.contains r then sext := sext.push c
  IO.println s!"STATEMENT constants: {sseen.size}; outside Lean core, Mathlib and IndexK: {sext}"
  for (m, n) in scnt.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"STATEMENT {m} {n}"
