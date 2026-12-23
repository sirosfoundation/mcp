-- SPDX-License-Identifier: Apache-2.0
-- Sampling and verification order follow TypedPresentation.
import Spec.Predicate.Joint

namespace Spec.Presentation
open OracleComp OracleSpec ENNReal
noncomputable section
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P)

abbrev Slots (X : Type) (Y : Fin P → Type) : Fin (P+1) → Type := Fin.cases X Y
abbrev Parameters := U × (∀ i, Slots a.Setup f.Setup i)
abbrev Packet := (Fin N → G) × (∀ i, Slots a.Proof f.Proof i)
abbrev Witness := (Fin L → F) × a.Auth × (∀ j, f.Aux j)

def realSetup : ProbComp (Parameters a f) := do
  let u ← c.setup
  let main ← a.method.setup
  let rest ← samples (Y := f.Setup) (fun j => (f.method j).setup)
  pure (u,Fin.cons (α := Slots a.Setup f.Setup) main rest)

def simSetup : ProbComp (Parameters a f) := do
  let u ← c.setup
  let main ← a.method.simulated
  let rest ← samples (Y := f.Setup) (fun j => (f.method j).simulated)
  pure (u,Fin.cons (α := Slots a.Setup f.Setup) main rest)

def verify (h : Parameters a f) (z : Request f) (pk : a.Key) (π : Packet a f) : Prop :=
  a.method.check h.1 (h.2 0) (Request.core f z pk π.1) (π.2 0) ∧
  ∀ j, (f.method j).check h.1 (h.2 j.succ) (Request.inputAt f z π.1 j) (π.2 j.succ)

def present (h : Parameters a f) (z : Request f) (pk : a.Key)
    (w : Witness a f) : ProbComp (Packet a f) := do
  let ρ ← samples (n := N) (fun _ => c.coins h.1)
  let v := fun i => c.apply h.1 (w.1 (z.committed i)) (ρ i)
  let main ← a.method.prove (h.2 0) h.1 (Request.core f z pk v) (w.1,w.2.1,ρ)
  let rest ← samples (Y := f.Proof) (fun j =>
    (f.method j).prove (h.2 j.succ) h.1 (Request.inputAt f z v j)
      ((fun l => (w.1 (z.committed (z.pick j l)),ρ (z.pick j l))),w.2.2 j))
  pure (v,Fin.cons (α := Slots a.Proof f.Proof) main rest)

def simulate (dummy : F) (h : Parameters a f) (z : Request f)
    (pk : a.Key) : ProbComp (Packet a f) := do
  let v ← samples (n := N) (fun _ => c.apply h.1 dummy <$> c.coins h.1)
  let main ← a.method.simulate (h.2 0) h.1 (Request.core f z pk v)
  let rest ← samples (Y := f.Proof) (fun j =>
    (f.method j).simulate (h.2 j.succ) h.1 (Request.inputAt f z v j))
  pure (v,Fin.cons (α := Slots a.Proof f.Proof) main rest)

def view (dummy : F) : View where
  Common := Unit
  Statement := Request f × a.Key
  Witness := Witness a f
  Output := Parameters a f × Packet a f
  valid _ x w := Claim f a x.1 x.2 w.1 w.2.1 w.2.2
  honest _ x w := realSetup c a f >>= fun h => Prod.mk h <$> present c a f h x.1 x.2 w
  simulate _ x := simSetup c a f >>= fun h => Prod.mk h <$> simulate c a f dummy h x.1 x.2
  accepts _ x z := verify a f z.1 x.1 x.2 z.2
end
end Spec.Presentation
