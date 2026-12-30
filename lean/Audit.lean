/-
  Audit

  Checks, as part of `lake build`, that no theorem under `PQTGProofs` rests
  on anything beyond the three axioms of Lean's own logic (`propext`,
  `Quot.sound`, `Classical.choice`).

  A proof left open, a proof delegated to compiled code, and a declared
  axiom all show up as an extra dependency, so each of them fails the build
  here. This is the same information `#print axioms` gives, for every
  theorem at once.

  It checks dependencies. It says nothing about whether a statement means
  what its name says; that is for a reader.
-/

import PQTGProofs

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    match ci with
    | .thmInfo _ => if (`PQTGProofs).isPrefixOf n then acc.push n else acc
    | _ => acc
  let mut bad : Array (Name × List Name) := #[]
  for n in names do
    let axs ← collectAxioms n
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    if !extra.isEmpty then
      bad := bad.push (n, extra)
  if names.isEmpty then
    throwError "Audit: no theorem found under PQTGProofs; the audit is not looking at anything"
  if !bad.isEmpty then
    throwError "Audit: theorems resting on more than Lean's own axioms: {bad.toList}"
  logInfo m!"Audit: {names.size} theorem declarations under PQTGProofs (generated ones included), none rests on more than propext, Quot.sound, Classical.choice"
