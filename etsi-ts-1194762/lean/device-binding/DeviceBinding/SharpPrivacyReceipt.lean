-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyIssue

/-! The issuer-side observation for a fixed raw input. Retain the
unblinded holder point, raw request, actual exponent draw, refusal or
complete successful record including the tag, and every visible outcome.
Only the presentation is simulated. The signing prefix is real. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Policy Trial Entry Table Result Setup Admissible)

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

structure Receipt (Raw : Type) where
  raw : Raw
  holderPoint : BlsG1
  coin : BLSScalar
  log : List (Entry Raw)

abbrev Transcript (Raw : Type) := Receipt Raw × PublicTrial

def receipt (e : BLSScalar) : Receipt Raw :=
  ⟨m,pk,e,(Honest.issue p x policy m pk e).toList⟩

def capture (e : BLSScalar) (z : Trial Raw) : Transcript Raw :=
  (⟨m,pk,e,z.log⟩,view p d hash x z)

variable [DecidableEq Address]

local notation "Empty" => (fun _ : Address => (none : Option FieldWord))

/-- The signer has already acted. The replacement presentation function
only branches on the presence of its record. It does not evaluate the
issuer equation or read the signed values to simulate a proof. -/
noncomputable def continueFrom (entry : Receipt Raw) : ProbComp (Transcript Raw) :=
  if entry.log.isEmpty then pure (entry,refusal Empty)
  else Prod.mk entry <$> joined nonce (fun n => simulateFull p d n hash cyclic Empty)

theorem log_at_coin (e : BLSScalar) {z : Trial Raw}
    (hz : z ∈ support (attempt p d hash cyclic x policy m pk h nonce start e)) :
    z.log = (receipt p x policy m pk e).log := by
  unfold attempt at hz
  unfold receipt
  split at hz
  next denied =>
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    rw [denied]
    rfl
  next a signed =>
    simp only [Honest.afterIssue,mem_support_bind_iff,support_map] at hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rw [signed]
    rfl

theorem same_coin (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (e : BLSScalar) :
    capture p d hash x m pk e <$>
        attempt p d hash cyclic x policy m pk h nonce Empty e =ᵈ
      continueFrom p d hash cyclic nonce (receipt p x policy m pk e) := by
  let src := attempt p d hash cyclic x policy m pk h nonce Empty e
  let saved := receipt p x policy m pk e
  have E : capture p d hash x m pk e <$> src =
      Prod.mk saved <$> (view p d hash x <$> src) := by
    rw [Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro z hz
    have H := log_at_coin p d hash cyclic x policy m pk h nonce Empty e hz
    simp only [Function.comp_apply,capture,H]
    rfl
  rw [E]
  refine ((attempt_law p d hash cyclic x policy m pk h v nonce setup ok e).map
    (Prod.mk saved)).trans ?_
  have iff := refusal_iff p d x policy m pk h v setup ok e
  unfold continueFrom receipt onCoin
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [ite_eq_left (iff.mp hs),map_pure]
    unfold saved receipt
    rw [hs]
    exact EvalDistEq.rfl
  | some a =>
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (iff.mpr u))
    rw [ite_eq_right H]
    unfold saved receipt
    rw [hs]
    exact EvalDistEq.rfl

noncomputable def captured : ProbComp (Transcript Raw) := do
  let e ← $ᵗ BLSScalar
  capture p d hash x m pk e <$> attempt p d hash cyclic x policy m pk h nonce start e

theorem captured_view :
    Prod.snd <$> captured p d hash cyclic x policy m pk h nonce start =
      view p d hash x <$> Honest.trial p d hash cyclic x policy m pk h nonce start := by
  rw [captured,trial_eq,map_bind,map_bind]
  apply bind_congr
  intro e
  rw [Functor.map_map]
  rfl

/-- A genuine sampled one-call issuer, followed by a public continuation.
No equality between issuer observations of different requests is asserted. -/
theorem same_input (setup : Setup p x) (ok : Admissible p d policy m pk h v) :
    captured p d hash cyclic x policy m pk h nonce Empty =ᵈ
      ((receipt p x policy m pk <$> ($ᵗ BLSScalar)) >>= continueFrom p d hash cyclic nonce) := by
  rw [bind_map_left]
  exact EvalDistEq.bind_right _ fun e => same_coin p d hash cyclic x policy m pk h v nonce setup ok e

end DeviceBinding.SharpDate.Privacy
