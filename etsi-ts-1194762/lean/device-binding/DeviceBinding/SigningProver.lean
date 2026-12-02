-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningTableLive
import Star.Oracle

/-! # The socket prover with an external signing oracle

A complete run records its own successful signing calls in chronological order.
The signature returned at call `j` depends on the message and the private reply
table. The prover can request new messages after seeing random oracle answers.
Only public challenge queries count toward the socket's query budget. -/

namespace DeviceBinding.Signing
open OracleComp OracleSpec

abbrev WithSigner (H Chal F Msg : Type) := Star.ProverSpec H Chal + (Msg →ₒ Option (Signature F))
abbrev PassLog (F Msg : Type) := Nat × Log F Msg

def advanceLog {F Msg : Type} (s : PassLog F Msg) (m : Msg) (v : Option (Signature F)) :
    PassLog F Msg := (s.1+1, match v with | none => s.2 | some sig => s.2 ++ [(m,sig)])

variable {H Chal F Msg O : Type}

/-- Compile a prover against a fixed private reply table, leaving its honest private
coins and public random-oracle calls at precisely the existing socket interface. -/
def fixedSignerImpl (tab : Nat × Msg → Option (Signature F)) : QueryImpl (WithSigner H Chal F Msg)
    (StateT (PassLog F Msg) (OracleComp (Star.ProverSpec H Chal))) :=
  fun t => match t with
    | .inl q => StateT.lift ((Star.ProverSpec H Chal).query q)
    | .inr m => fun s => let v := tab (s.1,m); pure (v, advanceLog s m v)

/-- The attached log is produced by the signing interface and is unavailable for editing by the prover. -/
def fixedSignerProver (tab : Nat × Msg → Option (Signature F))
    (P : OracleComp (WithSigner H Chal F Msg) O) : OracleComp (Star.ProverSpec H Chal) (O × Log F Msg) :=
  (fun r => (r.1, r.2.2)) <$> (simulateQ (fixedSignerImpl tab) P).run (0,[])

/-- Exactly the prover's public random-oracle calls spend the socket query budget. -/
def isChallenge {H Msg : Type} : (Nat ⊕ H) ⊕ Msg → Bool
  | .inl (.inr _) => true
  | _ => false

theorem fixedSignerProver_bound (tab : Nat × Msg → Option (Signature F))
    (P : OracleComp (WithSigner H Chal F Msg) O) (q : Nat)
    (hq : IsQueryBoundP P (fun t => isChallenge t = true) q) :
    IsQueryBoundP (fixedSignerProver tab P) (fun t => t.isRight = true) q := by
  unfold fixedSignerProver
  rw [isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hq (fun t st => ?_) _
  rcases t with (n | key) | m
  · simp only [fixedSignerImpl, StateT.run_lift, isChallenge, Bool.false_eq_true, ite_false]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [fixedSignerImpl, StateT.run_lift, isChallenge, ite_true]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · exact isQueryBoundP_pure _ _ _

end DeviceBinding.Signing
