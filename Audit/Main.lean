import Lean

/-! Local driver. Audit the source layout and the actual elaborated interface. -/

def main : IO Unit := do
  let pin ← IO.Process.output {cmd := "python3", args := #["Audit/freeze.py"]}
  IO.print pin.stdout
  IO.eprint pin.stderr
  if pin.exitCode != 0 then throw (IO.userError "statement freeze check failed")
  let a ← IO.Process.output {cmd := "python3", args := #["Audit/layers.py"]}
  IO.print a.stdout
  IO.eprint a.stderr
  if a.exitCode != 0 then throw (IO.userError "source audit failed")
  let b ← IO.Process.output {cmd := "lean", args := #["-j4","-DwarningAsError=true","Audit/Surface.lean"]}
  IO.print b.stdout
  IO.eprint b.stderr
  if b.exitCode != 0 then throw (IO.userError "environment audit failed")

  let c ← IO.Process.output {cmd := "lean", args := #["-j4","-DwarningAsError=true","Audit/Reachable.lean"]}
  IO.print c.stdout
  IO.eprint c.stderr
  if c.exitCode != 0 then throw (IO.userError "dependency audit failed")

  let d ← IO.Process.output {cmd := "lean", args := #["-j4","-DwarningAsError=true","Audit/Proofs.lean"]}
  IO.print d.stdout
  IO.eprint d.stderr
  if d.exitCode != 0 then throw (IO.userError "theorem inventory check failed")

  let e ← IO.Process.output {cmd := "lean", args := #["-j4","-DwarningAsError=true","Audit/Concrete.lean"]}
  IO.print e.stdout
  IO.eprint e.stderr
  if e.exitCode != 0 then throw (IO.userError "complete theorem audit failed")

  for file in ["Audit/CR8Equivalence.lean", "Audit/CR8Projection.lean","Audit/Reuse.lean"] do
    let extra ← IO.Process.output {cmd := "lean", args := #["-j4","-DwarningAsError=true",file]}
    IO.print extra.stdout
    IO.eprint extra.stderr
    if extra.exitCode != 0 then throw (IO.userError ("failed " ++ file))
