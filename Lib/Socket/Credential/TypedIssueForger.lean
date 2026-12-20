-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueGame

/-! # The one program that needs an external signer

The forger uses the committed-disclosure reader alone. It never uses
the predicate readers, private generation coins, issuer secret or log.
The same prefix, successful records and post-issuance nonce occur in
the scoring experiment. The signature is checked on the encoded vector
by the public verifier. No strong-unforgeability assumption is needed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)

variable (i : Issuer d) (p : Wallet d i) (e : CoreReader d i p)

def signed (w : Cred d) : Values d × d.A := (w.1,w.2.1)

def finish (pk : d.PK) (h : Params d) (t : p.T) : ProbComp (Option (Values d × d.A)) := do
  let n ← i.nonce
  Option.map (signed d) <$> e pk h t n

noncomputable def forger (pk : d.PK) :=
  Issuance.publicProgram (policy d i) (setup d) p.before (finish d i p e) pk

theorem calls (s : ℕ)
    (bound : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s)
    (pk : d.PK) :
    IsQueryBoundP (forger d i p e pk) (fun u => u.isRight = true) s :=
  Issuance.public_calls _ _ _ _ s bound pk

abbrev Report := i.Key × Option (Values d × d.A) × List (Values d)

def deliver (y : Sample d i p) : Report d i :=
  (y.1.2.1.1,y.2.map (signed d),y.1.2.1.2.2)

def forgery (z : Report d i) : Prop :=
  ∃ m a, z.2.1 = some (m,a) ∧ d.verify (i.publicKey z.1) m a ∧ m ∉ z.2.2

noncomputable def advantage :=
  Pr{let z ← Pair.machineTrial (signer d i) (forger d i p e)}[forgery d i z]

theorem public_law :
    Pair.machineTrial (signer d i) (forger d i p e) =ᵈ
      deliver d i p <$> trial d i p e := by
  refine (Issuance.public_trace (setup d) (signer d i) (policy d i) p.before
    (finish d i p e)).trans ?_
  have ident (ms : List (Fin d.L → d.F)) : ms.map (policy d i).code = ms := List.map_id ms
  simp only [Issuance.trace,finish,trial,play,invoke,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]
  erw [map_eq_bind_pure_comp]
  simp only [bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun h => EvalDistEq.bind_right _ fun t =>
    EvalDistEq.bind_right _ fun n => EvalDistEq.bind_right _ fun w => ?_
  erw [ident t.2.2]
  rfl

theorem advantage_eq :
    advantage d i p e =
      Pr{let y ← trial d i p e}[forgery d i (deliver d i p y)] := by
  erw [advantage,(public_law d i p e).prEvent_eq,prEvent_map]

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
