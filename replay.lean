import Lean.Replay

/-! Optional post-build check. No declarations from this file are imported
by the proof. Load one module once, extract the closed proof dependency
graph, and replay that graph into an empty kernel environment with trust
level zero. This uses the kernel shipped with the pinned Lean toolchain. -/

open Lean

private def proofClosure (env : Kernel.Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut queue := roots.toArray
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if found.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Non-kernel declaration {n}"
    if ci.isAxiom && ![`propext, `Classical.choice, `Quot.sound].contains n then
      throw <| IO.userError s!"Unexpected axiom {n}"
    found := found.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !found.contains dep then queue := queue.push dep
    match ci with
    | .inductInfo val =>
      for dep in val.all do
        if !found.contains dep then queue := queue.push dep
    | .quotInfo _ =>
      for dep in [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq] do
        if !found.contains dep then queue := queue.push dep
    | _ => pure ()
  return found

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (mod, roots) := match args with
    | [] => (`QuantumCapacity.Noncomputability,
        [`QuantumCapacity.not_uniform, `QuantumCapacity.not_two_bit_approximation,
         `QuantumCapacity.haltingReduction, `QuantumCapacity.Coding.capacity_eq_regularized])
    | m :: cs => (m.toName, cs.map String.toName)
  if roots.isEmpty then throw <| IO.userError "Pass a module followed by one or more theorem names"
  let out ← IO.getStdout
  out.putStrLn s!"Reading {mod}"
  out.flush
  let env ← importModules #[{module := mod}] {} (trustLevel := 0)
  let decls ← proofClosure env.toKernelEnv roots
  let axioms := (decls.toList.filter (·.2.isAxiom)).map Prod.fst
  out.putStrLn s!"Replaying {decls.size} declarations from an empty environment. Axioms {axioms}"
  out.flush
  let kernel ← (← mkEmptyEnvironment (trustLevel := 0)).toKernelEnv.replay decls
  for n in roots do
    let some (.thmInfo thm) := kernel.find? n | throw <| IO.userError s!"Missing theorem {n}"
    let some (.thmInfo old) := decls[n]? | throw <| IO.userError s!"Invalid root {n}"
    unless old.type == thm.type && old.value == thm.value do
      throw <| IO.userError s!"Different statement or proof at {n}"
    out.putStrLn s!"Verified {n}"
