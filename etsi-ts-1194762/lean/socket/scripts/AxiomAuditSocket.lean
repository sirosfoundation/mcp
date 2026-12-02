-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.All
import Socket.FirstAccepting
/-!
Axiom audit (scripts/check-socket.sh): every declaration in a `Socket.*` module may depend only
on `propext`, `Classical.choice` and `Quot.sound`; this covers everything it uses from VCV-io,
PolyFun, cslib, Mathlib and lean/star, so a `sorry` there that reaches a Socket theorem fails the
audit (`sorryAx`). Then `#print axioms` for each top theorem listed in `scripts/tops-socket.txt`; a listed
name that does not exist yet is reported as `PENDING` (its `…Statement` exists, the theorem does
not). Fails (an error, so `lean` exits non-zero) on any other axiom.
-/
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let pkg : Name := `Socket
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  for (name, _) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | none => pure ()
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if pkg.isPrefixOf mod && !name.isInternal then
        checked := checked + 1
        let axs ← collectAxioms name
        for a in axs do
          unless allowed.contains a do
            bad := bad.push s!"{name} ({mod}) depends on {a}"
  -- the top theorems, one fully qualified name per line ('#' comments allowed)
  let tops ← (do
    let t ← IO.FS.readFile "scripts/tops-socket.txt"
    pure <| (t.splitOn "\n").filterMap fun l =>
      let l := ((l.splitOn "#")[0]!).trimAscii.toString
      if l.isEmpty then none else some l.toName)
  for n in tops do
    if env.contains n then
      let axs ← collectAxioms n
      logInfo m!"#print axioms {n}: {axs.toList}"
    else
      logInfo m!"PENDING: {n}"
  if bad.isEmpty then
    logInfo m!"axiom audit: {checked} declarations, none depends on an axiom other than propext, Classical.choice, Quot.sound"
  else
    throwError m!"axiom audit failed:\n{"\n".intercalate bad.toList}"
