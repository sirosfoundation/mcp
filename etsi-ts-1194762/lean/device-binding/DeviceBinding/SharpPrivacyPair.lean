-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixture

/-! A functional instance of the sampled one-presentation laws.
Use a single public request, the same parameter-dependent digest rule,
nonce law and initial table, with different raw inputs and holders.
The issuer sees the differing inputs. Only the presentation experiment
is compared. This fixture has explicitly related generators. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)
open Sampled

namespace PairTest

variable (b : Fixture.Basis)

local notation "Reg" => registration b

def common (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
    (prior : Parameters → Table) : Scope :=
  ⟨fun _ => Fixture.request,hash,nonce,prior⟩

variable (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
    (prior : Parameters → Table)
local notation "S" => common hash nonce prior

theorem covered (p : Parameters) (hp : (Reg).Installed p) :
    good S Reg (first b) p ∧ good S Reg (second b) p :=
  ⟨⟨1,(both b p hp).1⟩,⟨2,(both b p hp).2⟩⟩

theorem positive : 0 < (1 - Honest.fee)^3 := by
  have h : (1 : ℝ≥0∞) < blsOrder := by exact_mod_cast (by decide : 1 < blsOrder)
  have f : Honest.fee < 1 := ENNReal.inv_lt_one.mpr h
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (tsub_pos_of_lt f)))

variable [DecidableEq Address]

/-- Each plan can actually succeed. This includes the issuer refusal
and both wallet guards, for every common starting table. -/
theorem success :
    let a := plan S (first b)
    let c := plan S (second b)
    Pr{let z ← (Reg).sampled ((Reg).holderClient a)}[(Reg).Scored a z] =
        (1 - Honest.fee)^3 ∧
    Pr{let z ← (Reg).sampled ((Reg).holderClient c)}[(Reg).Scored c z] =
        (1 - Honest.fee)^3 ∧
    0 < (1 - Honest.fee)^3 :=
  ⟨(Reg).sampled_exact _ (fun p hp => (covered b hash nonce prior p hp).1),
   (Reg).sampled_exact _ (fun p hp => (covered b hash nonce prior p hp).2), positive⟩

/-- All occupied cells at this nonce can be used to witness the cover,
including any responses from earlier attempts. -/
theorem covered_pair (m : ℕ)
    (cap : ∀ p, (Reg).Installed p → limited S m p) :
    tv (real S Reg (first b)) (simulated S Reg) ≤ rate m ∧
    tv (real S Reg (second b)) (simulated S Reg) ≤ rate m ∧
    tv (real S Reg (first b)) (real S Reg (second b)) ≤ rate m := by
  have h := covered b hash nonce prior
  exact ⟨sampled_privacy S Reg _ m (fun p hp => ⟨(h p hp).1,cap p hp⟩),
    sampled_privacy S Reg _ m (fun p hp => ⟨(h p hp).2,cap p hp⟩),
    sampled_two S Reg _ _ m (fun p hp => ⟨(h p hp).1,(h p hp).2,cap p hp⟩)⟩

local notation "Empty" => common hash nonce (fun _ _ => none)

/-- Both actual signing clients produce the same public law as one
simulation from the public point and the common parameters. -/
theorem fresh_pair :
    (real Empty Reg (first b) =ᵈ simulated Empty Reg) ∧
    (real Empty Reg (second b) =ᵈ simulated Empty Reg) ∧
    (real Empty Reg (first b) =ᵈ real Empty Reg (second b)) := by
  have h := covered b hash nonce (fun _ _ => none)
  exact ⟨Sampled.fresh Empty Reg _ (fun p hp => (h p hp).1) (fun _ _ => rfl),
    Sampled.fresh Empty Reg _ (fun p hp => (h p hp).2) (fun _ _ => rfl),
    Sampled.fresh_two Empty Reg _ _ h (fun _ _ => rfl)⟩

end PairTest

end DeviceBinding.SharpDate.Privacy
