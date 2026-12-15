-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ExampleIssuer
import Socket.Credential.MachineGame

/-! # One private tape, refusal and repeated requests

A finite regression only. A non-admitted request cannot consume the
tape. A forwarded refusal does. Issuing the same vector twice yields
two different replies. Both successes are kept. Exhaustion refuses.
The two possible tapes give opposite orders of the two reply tags. -/

open OracleComp OracleSpec
namespace Socket.Credential.Example

abbrev Tickets := List (Fin 2)
abbrev Response := Option (scheme.Auth × Fin 2)
abbrev Calls := Phase1Spec (Fin 3) (Fin 8) (Fin 2) scheme.Auth K 3

def tickets (b : Fin 2) : Tickets := [0,b,1-b]

noncomputable def rolling : Machine scheme scheme.Auth (Fin 2) Tickets where
  keyGen := pure true
  initial _ := tickets <$> ($ᵗ (Fin 2))
  step _ d t m := match t with
    | [] => (none,[])
    | r :: rs => (if m 0 = 1 then some ((d,m),r) else none,rs)

def query (M : Fin 3 → K) : OracleComp Calls Response := liftM (Calls.query (.inr M))

def requests : OracleComp Calls (List Response) := do
  let a ← query (fun _ => 0)
  let b ← query refused
  let c ← query raw
  let d ← query raw
  let e ← query raw
  pure [a,b,c,d,e]

def replies (b : Fin 2) : List Response :=
  [none,none,some (vec.witness,b),some (vec.witness,1-b),none]

theorem exactRequests (b : Fin 2) :
    (simulateQ (rolling.phase true frame.enc frame.admits) requests).run
      ((fun _ => none),tickets b,[]) =
      pure (replies b,(fun _ => none),[],[raw,raw]) := by
  classical
  have bad : ¬ frame.admits (fun _ => 0) := by
    change ¬ ((0 : K) = 2 ∧ (0 : K) = 3)
    decide
  have allow : frame.admits raw := issued.1
  have deny := admitted_refusal.1
  have no : (frame.enc ∘ refused) 0 ≠ 1 := by decide
  have yes : (frame.enc ∘ raw) 0 = 1 := by decide
  simp only [requests,query,simulateQ_bind,simulateQ_spec_query,Machine.phase,StateT.run,
    ite_eq_right bad,ite_eq_left deny,ite_eq_left allow,Machine.call,rolling,tickets,
    ite_eq_right no,ite_eq_left yes,Machine.record,ite_true]
  rfl

theorem privateOrder :
    (do
      let t ← rolling.initial true
      (simulateQ (rolling.phase true frame.enc frame.admits) requests).run
        ((fun _ => none),t,[])) =
      (fun b => (replies b,(fun _ => none),[],[raw,raw])) <$> ($ᵗ (Fin 2)) := by
  change (tickets <$> ($ᵗ (Fin 2)) >>= _) = _
  rw [bind_map_left,map_eq_bind_pure_comp]
  exact bind_congr exactRequests

theorem distinctReplies : replies 0 ≠ replies 1 := by decide

end Socket.Credential.Example
