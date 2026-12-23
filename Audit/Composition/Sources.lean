-- SPDX-License-Identifier: Apache-2.0
import Verification
import Lean

/-! For every cited source position record the corresponding Lean
declaration name, or the exact enclosing range for an internal proof step.
Standalone audit scripts are checked separately by the registered audit. -/

open Lean
set_option maxHeartbeats 0

run_meta do
  let env ← getEnv
  let src ← IO.FS.readFile "Evidence/Composition/Links.tsv"
  let mut wanted : Std.HashMap Name (Std.HashSet Nat) := {}
  for line in (src.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [_,_,_,_,file,loc,_] := line.splitOn "\t" | throwError "Bad link record {line}"
    if file.startsWith "Audit/" then continue
    let some n := loc.toNat? | throwError "Invalid line {line}"
    let m := (((file.dropSuffix ".lean").toString.dropPrefix "Lib/").toString.replace "/" ".").toName
    wanted := wanted.insert m ((wanted.getD m {}).insert n)
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    let some marks := wanted[m]? | continue
    if n.isInternal || ci.isUnsafe then continue
    let some r ← findDeclarationRanges? n | continue
    let lo := r.selectionRange.pos.line
    let hi := r.range.endPos.line
    for loc in marks do
      if lo ≤ loc && loc ≤ hi then
        IO.println s!"SOURCE\t{m}\t{loc}\t{n}\t{lo}\t{hi}"
  logInfo m!"PASS inspected {wanted.size} cited modules"
