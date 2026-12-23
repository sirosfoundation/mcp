-- SPDX-License-Identifier: Apache-2.0
import Proofs.Composition.Order
import Spec.Composition.Honest

/-!
Expose the joint distribution behind the actual specification algorithms.
One randomizer per committed position is shared wherever that position
occurs. Publishing the same pair of output blocks also describes simulation.
-/

namespace Proofs.Composition
open Spec Spec.Presentation OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P)

variable (dummy : F) (x : Request f) (pk : a.Key) (w : Witness a f) (u : U)
local notation "V" => (Presentation.view c a f dummy)
local notation "Head" => (a.view c)
local notation "Tail" => (f.view c)
local notation "aux" => (witnesses a f x w)

def withProofs {H T O : Type} (head : ProbComp H) (tail : ProbComp T)
    (out : H → T → O) : ProbComp O := head >>= fun h => out h <$> tail

def realAt : ProbComp (Parameters a f × Packet a f) := do
  let r ← samples (n := N) (fun _ => c.coins u)
  withProofs ((Head).honest u (Request.core f x pk (values c a f x w u r)) (w.1,w.2.1,r))
    ((Tail).honest u (x,values c a f x w u r) (aux r)) (publish a f u (values c a f x w u r))

def publicAt (v : Fin N → G) : ProbComp (Parameters a f × Packet a f) :=
  withProofs ((Head).simulate u (Request.core f x pk v))
    ((Tail).simulate u (x,v)) (publish a f u v)

def simulatedAt : ProbComp (Parameters a f × Packet a f) := do
  let v ← samples (n := N) (fun _ => c.apply u dummy <$> c.coins u)
  publicAt c a f x pk u v

theorem realLaw : (V).honest () (x,pk) w =ᵈ (c.setup >>= realAt c a f x pk w) := by
  delta Presentation.view
  delta realSetup present
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  have h := Products.schedule (S := f.Setup) (Y := f.Proof)
    (samples (n := N) (fun _ => c.coins u))
    a.method.setup (fun j => (f.method j).setup)
    (fun r s => a.method.prove s u (Request.core f x pk (values c a f x w u r)) (w.1,w.2.1,r))
    (fun r j s => (f.method j).prove s u (Request.inputAt f x (values c a f x w u r) j) (aux r j))
    (fun r => publish a f u (values c a f x w u r))
  exact h

theorem simulatedLaw :
    (V).simulate () (x,pk) =ᵈ (c.setup >>= simulatedAt c a f dummy x pk) := by
  delta Presentation.view
  delta simSetup Presentation.simulate
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  have h := Products.schedule (S := f.Setup) (Y := f.Proof)
    (samples (n := N) (fun _ => c.apply u dummy <$> c.coins u))
    a.method.simulated (fun j => (f.method j).simulated)
    (fun v s => a.method.simulate s u (Request.core f x pk v))
    (fun v j s => (f.method j).simulate s u (Request.inputAt f x v j))
    (publish a f u)
  exact h

theorem validInputs (ok : Claim f a x pk w.1 w.2.1 w.2.2) (r : Fin N → R) :
    (Head).valid u (Request.core f x pk (values c a f x w u r)) (w.1,w.2.1,r) ∧
    (Tail).valid u (x,values c a f x w u r) (aux r) :=
  ⟨⟨ok.1,ok.2.1,fun _ => rfl⟩,fun j => ⟨fun _ => rfl,ok.2.2 j⟩⟩

theorem decision (v : Fin N → G) (h : a.Setup × a.Proof) (t : f.Output) :
    (V).accepts () (x,pk) (publish a f u v h t) ↔
      (Head).accepts u (Request.core f x pk v) h ∧ (Tail).accepts u (x,v) t :=
  Iff.rfl

end
end Proofs.Composition
