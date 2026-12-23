import Audit.Sanity.Boundary
import Audit.Sanity.Fixed
import Audit.Sanity.PairTest
import Audit.Sanity.ReaderDrops
import Audit.Sanity.Small
import Audit.Sanity.Scalar
import Audit.Sanity.Hidden
import Audit.Sanity.Members
import Audit.Sanity.Extra
import Audit.Sanity.OracleTests
import Audit.Sanity.ServiceTest
import Audit.Sanity.Composition
import Audit.Sanity.Attribution
import Audit.Sanity.RowChecks
import Audit.Sanity.Privacy
import Audit.Sanity.Native
import Audit.Sanity.MultipleTest
import Audit.Sanity.Bridge
import Lean

open Lean in
run_meta do
  let env ← getEnv
  let mods := #["Support","UnitSample","Coins","Composition","Private","Members","Small","Scalar","Hidden",
    "ReaderDrops","Fixed","Finite","Boundary","Extra","PairTest","OracleTests","ServiceTest",
    "Rows","RowCoins","RowChecks","Bridge","MultipleTest","Native","Attribution","Issuers","Privacy"]
  let mut found := 0
  let mut count := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if mods.contains (m.toString.dropPrefix "Audit.Sanity.").toString && m.toString.startsWith "Audit.Sanity." then
      found := found + 1
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | throwError "absent {n}"
        if ci.isUnsafe then throwError "unsafe {n}"
        if ci.isAxiom then throwError "new axiom {n}"
        for ax in ← collectAxioms n do
          unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {n}"
        count := count + 1
      IO.println s!"CHECKED {m}"
  unless found == mods.size do throwError "missing test imports"
  IO.println s!"PASS {count} stored declarations across {found} test modules"
