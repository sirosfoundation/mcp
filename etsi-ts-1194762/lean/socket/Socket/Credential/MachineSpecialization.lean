-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineJoint
import Socket.Credential.BbsGame

/-! # The original deterministic issuer as an exact special case
The call, encoded message, response, cache and successful raw log all
agree, including duplicate requests and both kinds of refusal. -/

open OracleComp OracleSpec
namespace Socket.Credential.Issuance

variable {F A B : Type} {L : ℕ} {I : Scheme F L} (J : Issuance I A B)

def toMachine : Machine I A B Unit where
  keyGen := J.keyGen
  initial _ := pure ()
  step k d _ m := (J.sign k d m, ())

variable {H Chal Msg : Type} [DecidableEq H] [SampleableType Chal]
  (k : I.Key) (enc : Msg → F) (ok : (Fin L → Msg) → Prop)

theorem oneCall (q : (Phase1Spec H Chal B A Msg L).Domain)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) :
    (J.toMachine.phase k enc ok q).run (σ,(),log) =
      (fun z => (z.1,z.2.1,(),z.2.2)) <$> (phase1Impl (J.offer enc ok k) q).run (σ,log) := by
  classical
  rcases q with u | m
  · have l : (J.toMachine.phase k enc ok (.inl u)).run (σ,(),log) =
        (fun z => (z.1,z.2,(),log)) <$> (roImpl u).run σ := by
      rw [map_eq_bind_pure_comp]
      rfl
    have r : (phase1Impl (J.offer enc ok k) (.inl u)).run (σ,log) =
        (fun z => (z.1,z.2,log)) <$> (roImpl u).run σ := by
      rw [map_eq_bind_pure_comp]
      rfl
    rw [l,r,Functor.map_map]
  · by_cases permitted : ok m
    · cases ans : J.sign k (I.domain (I.pk k)) (enc ∘ m) <;>
        simp [Machine.phase,Machine.call,Machine.record,toMachine,phase1Impl,offer,issue,
          permitted,ans,StateT.run]
    · simp [Machine.phase,phase1Impl,offer,permitted,StateT.run]

theorem samePrefix {α : Type} (P : OracleComp (Phase1Spec H Chal B A Msg L) α)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) :
    (simulateQ (J.toMachine.phase k enc ok) P).run (σ,(),log) =
      (fun z => (z.1,z.2.1,(),z.2.2)) <$>
        (simulateQ (phase1Impl (J.offer enc ok k)) P).run (σ,log) := by
  induction P using OracleComp.inductionOn generalizing σ log with
  | pure x => simp
  | query_bind u f ih =>
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    rw [oneCall,bind_map_left,map_bind]
    exact bind_congr fun z => ih z.1 z.2.1 z.2.2

end Socket.Credential.Issuance
