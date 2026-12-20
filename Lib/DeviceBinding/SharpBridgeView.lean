-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrefixCharge

/-! Forget the replay report and its counter. Keep the actual prefix,
registration, issuer and one original trial including a possible refusal.
The observer and acceptance test are experiment-side functions. The
contact test on a released presentation uses public inputs only. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online Privacy.Sampled
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Original (H Raw : Type) :=
  (H × Honest.Table) × Registration Raw × BLSScalarˣ × Honest.Trial Raw

variable {H Raw : Type}

def strip (z : Profile.Prefix.Trial H Raw) : Original H Raw :=
  (z.1,z.2.1,z.2.2.1,(attachReplay z.2.2.2).1)

/-- This retained observer includes the sampled key and real signing
coin. It is not a public algorithm for verifying a packet. -/
noncomputable def observe (r : Profile.Rules) (z : Original H Raw) :
    (H × Honest.Table) × Registration Raw × Profile.Visible :=
  let k := z.2.2.1
  let t := z.2.2.2
  (z.1,z.2.1,k,Privacy.Coin.read k t,fromTrial (Profile.Prefix.scope r z.1.2) z.2.1 k t)

def accepts (r : Profile.Rules) (i : Inputs Raw) (z : Original H Raw) : Prop :=
  let R := z.2.1
  let k := z.2.2.1
  let p := R.parameters k
  Honest.Success p (r.range p) r.hash k (R.policy p) (i.raw p) (i.point p) z.2.2.2

/-- No signing secret or log needed to test the three retained addresses.
No nonce or no released packet means no contact. -/
def readContact (p : Parameters) (d : Request) (hash : Digest) (prior : Honest.Table)
    (nonce : Option PluginNonce) (result : Honest.Result) : Prop :=
  ∃ n o, nonce = some n ∧ Honest.retain p d n hash result = some o ∧
    ¬ Replay.Fresh p d n hash prior o.1

def contact (r : Profile.Rules) (z : Original H Raw) : Prop :=
  let p := z.2.1.parameters z.2.2.1
  readContact p (r.range p) r.hash z.1.2 z.2.2.2.nonce z.2.2.2.result

theorem readContact_iff (p : Parameters) (d : Request) (hash : Digest)
    (prior : Honest.Table) (x : BLSScalar) (trial : Honest.Trial Raw) :
    readContact p d hash prior trial.nonce trial.result ↔
      Privacy.Exact.contact p d hash prior (Privacy.view p d hash x trial) := by
  have E (n : PluginNonce) (o : Packet) :
      Honest.readQueries p d n hash o = Replay.key p d n hash o := by
    funext j
    fin_cases j <;> rfl
  rcases trial with ⟨log,n,packet,final⟩
  cases n <;> cases packet <;>
    simp [readContact,Honest.retain,Privacy.Exact.contact,Privacy.view,Privacy.Occupied,
      Replay.Fresh,E,Option.isSome_iff_ne_none]

variable (r : Profile.Rules) (i : Inputs Raw) (z : Profile.Prefix.Trial H Raw)

theorem observe_strip : observe r (strip z) = Profile.AfterKey.showRun r z := rfl

theorem accepts_strip : accepts r i (strip z) ↔ Profile.Prefix.accepts r i z := Iff.rfl

theorem contact_strip : contact r (strip z) ↔ Profile.Prefix.contact r i z :=
  let p := z.2.1.parameters z.2.2.1
  readContact_iff p (r.range p) r.hash z.1.2 z.2.2.1 (strip z).2.2.2

end DeviceBinding.SharpDate.Bridge
