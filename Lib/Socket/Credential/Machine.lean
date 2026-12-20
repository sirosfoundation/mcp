-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Forward

/-! # An issuer with a single private tape for the whole pre-nonce transcript

The challenger samples the tape once given the key. It may also contain
a cursor and a cache. Refused policy requests do not reach the issuer.
Every forwarded request moves to the state actually returned by the
issuer, even on refusal. Only successful replies extend either log. -/

open OracleComp OracleSpec
namespace Socket.Credential

variable {F A B T : Type} {L : ℕ} {I : Scheme F L}

structure Machine (I : Scheme F L) (A B T : Type) where
  keyGen : ProbComp I.Key
  initial : I.Key → ProbComp T
  step : I.Key → I.Domain → T → (Fin L → F) → Option (A × B) × T

namespace Machine
open Issuance
variable (J : Machine I A B T)

def call (k : I.Key) (t : T) (v : Fin L → F) :=
  J.step k (I.domain (I.pk k)) t v

def record {M : Type} (m : M) (r : Option (A × B)) (log : List M) :=
  if r.isSome then m :: log else log

def signImpl (k : I.Key) :
    QueryImpl (unifSpec + Send F A B L) (StateT (T × List (Fin L → F)) ProbComp) :=
  fun i => match i with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr m => fun ⟨t,log⟩ =>
        let y := J.call k t m
        pure (y.1, y.2, record m y.1 log)

variable {Msg H Chal : Type} [DecidableEq H] [SampleableType Chal]

open Classical in
noncomputable def phase (k : I.Key) (enc : Msg → F) (ok : (Fin L → Msg) → Prop) :
    QueryImpl (Phase1Spec H Chal B A Msg L) (StateT (Cache H Chal × T × List (Fin L → Msg)) ProbComp) :=
  fun i => match i with
    | .inl h => fun ⟨σ,t,log⟩ => do
        let (r,σ') ← (roImpl h).run σ
        pure (r,σ',t,log)
    | .inr M => fun ⟨σ,t,log⟩ =>
        if ok M then
          let y := J.call k t (enc ∘ M)
          pure (y.1,σ,y.2,record M y.1 log)
        else pure (none,σ,t,log)

theorem signImpl_liftComp (k : I.Key) {α : Type} (oa : ProbComp α)
    (s : T × List (Fin L → F)) :
    (simulateQ (signImpl J k) (liftComp oa (unifSpec + Send F A B L))).run s =
      (fun a => (a, s)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ (signImpl J k) (liftComp (liftM (unifSpec.query t) : ProbComp _)
        (unifSpec + Send F A B L))).run s = (fun a => (a, s)) <$> liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change (simulateQ (signImpl J k)
        (liftM ((unifSpec + Send F A B L).query (.inl t)))).run s = _
      rw [simulateQ_spec_query]
      simp [signImpl]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun a => ih a s

theorem oneCall (k : I.Key) (enc : Msg → F)
    (ok : (Fin L → Msg) → Prop) (i : (Phase1Spec H Chal B A Msg L).Domain)
    (σ : Cache H Chal) (t : T) (log : List (Fin L → Msg)) :
    (simulateQ (J.signImpl k) ((forward enc ok i).run σ)).run
        (t,log.map fun M i => enc (M i)) =
      (fun z => ((z.1,z.2.1),z.2.2.1,z.2.2.2.map fun M i => enc (M i))) <$>
        (J.phase k enc ok i).run (σ,t,log) := by
  classical
  rcases i with h | M
  · have e : (forward (H := H) (Chal := Chal) (A := A) (B := B) enc ok (.inl h)).run σ =
        liftComp ((roImpl h).run σ) (unifSpec + Send F A B L) := rfl
    rw [e,signImpl_liftComp]
    simp only [phase, StateT.run, map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · by_cases policy : ok M
    · have hmap : (record M (J.call k t (enc ∘ M)).1 log).map (fun m i => enc (m i)) =
          record (enc ∘ M) (J.call k t (enc ∘ M)).1 (log.map fun m i => enc (m i)) := by
        unfold record
        split <;> rfl
      simp [forward,phase,policy,StateT.run,signImpl,hmap]
      rfl
    · simp [forward,phase,policy,StateT.run]
      rfl

theorem phaseWorld (k : I.Key) (enc : Msg → F)
    (ok : (Fin L → Msg) → Prop) {α : Type} (P : OracleComp (Phase1Spec H Chal B A Msg L) α)
    (σ : Cache H Chal) (t : T) (log : List (Fin L → Msg)) :
    (simulateQ (J.signImpl k) ((simulateQ (forward enc ok) P).run σ)).run
        (t,log.map fun M i => enc (M i)) =
      (fun z => ((z.1,z.2.1),z.2.2.1,z.2.2.2.map fun M i => enc (M i))) <$>
        (simulateQ (J.phase k enc ok) P).run (σ,t,log) := by
  induction P using OracleComp.inductionOn generalizing σ t log with
  | pure x => simp
  | query_bind i f ih =>
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    rw [oneCall,bind_map_left,map_bind]
    exact bind_congr fun z => ih z.1 z.2.1 z.2.2.1 z.2.2.2

end Machine
end Socket.Credential
