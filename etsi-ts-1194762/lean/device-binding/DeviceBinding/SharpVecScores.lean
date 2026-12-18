-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecSampleRecovery

namespace DeviceBinding.SharpVec.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest.Online OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
variable {L N D : ℕ} {Msg St Nonce : Type}
variable (R : Registration L N D Msg) (V : Strategy L N D Msg St Nonce)
    [DecidableEq (Address L N D)] [SampleableType Nonce] (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => play R V q₂ limit


def keyOut (r : Option (Report L N)) : Option BLSScalar :=
  match exceptionalOut r with
  | some (.inl k) => some k
  | _ => none

def zeroOut (r : Option (Report L N)) : Option (BLSScalar × (Fin L → BLSScalar)) :=
  match exceptionalOut r with
  | some (.inr hv) => some hv
  | _ => none

def KeyWin (p : Config L N D) (key : Option BLSScalar) : Prop :=
  match key with
  | some y => y • p.bases.issuerBase = p.issuer
  | none => False

def ZeroWin (p : Config L N D) (item : Option (BLSScalar × (Fin L → BLSScalar))) : Prop :=
  match item with
  | some hv => signedPoint p.bases (hv.1 • p.bases.holderBase) hv.2 = 0
  | none => False

omit [DecidableEq (Address L N D)] [SampleableType Nonce] in
theorem exceptional_split (p : Config L N D) {U : Type} (src : ProbComp U)
    (out : U → Option (Report L N)) (log : U → Log L Msg) :
    Pr{let z ← src}[exceptional p (exceptionalOut (out z),log z)] =
      Pr{let z ← src}[KeyWin p (keyOut (out z))] +
      Pr{let z ← src}[ZeroWin p (zeroOut (out z))] := by
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not src _
    (fun z => KeyWin p (keyOut (out z)))]
  congr 1 <;> apply prEvent_congr <;> intro z <;> unfold keyOut
  all_goals
    try unfold zeroOut
    cases exceptionalOut (out z) with
    | none => simp [exceptional,KeyWin,ZeroWin]
    | some e => cases e <;> simp [exceptional,KeyWin,ZeroWin,Bases.tests]

theorem split_at_key (k : Issuer) :
    let p := R.parameters k
    Pr{let z ← challenge p k (R.policy p) (client V q₂ limit exceptionalOut)}[exceptional p z] =
      Pr{let z ← challenge p k (R.policy p) (client V q₂ limit keyOut)}[KeyWin p z.1] +
      Pr{let z ← challenge p k (R.policy p) (client V q₂ limit zeroOut)}[ZeroWin p z.1] := by
  dsimp only
  rw [at_key,at_key,at_key, reporter_law,reporter_law,reporter_law,
    prEvent_map,prEvent_map,prEvent_map]
  let p := R.parameters k
  exact exceptional_split p (run R V q₂ limit k)
    (fun r => submit p (V.nonce p r.1.2.1) V.hash r.1.2.2) (fun r => r.1.1)

theorem four_scores :
    charge R V q₂ limit =
      Pr{let z ← R.sampled (client V q₂ limit credentialOut)}[forged (R.parameters z.1) z.1 z.2] +
      (Pr{let z ← R.sampled (client V q₂ limit keyOut)}[KeyWin (R.parameters z.1) z.2.1] +
       Pr{let z ← R.sampled (client V q₂ limit zeroOut)}[ZeroWin (R.parameters z.1) z.2.1]) +
      Pr{let z ← R.sampled (client V q₂ limit relationOut)}[related (R.parameters z.1) z.2] := by
  unfold charge
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  simp only [Registration.sampled,prEvent_bind_eq_sum_fintype,prEvent_map,
    ← Finset.sum_add_distrib,← mul_add]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (HMul.hMul _) (split_at_key R V q₂ limit k)

end DeviceBinding.SharpVec.Keyed.Sample
