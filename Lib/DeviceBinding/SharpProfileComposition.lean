-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileSecurity
import DeviceBinding.SharpHonestCommonSampled

/-! A single scope for recovery, completeness and designated-verifier
privacy with a sampled registration and a uniform independent 32-byte
nonce. The final comparison includes both real signing attempts in
both worlds. The single-signer comparison omits the private record. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {I Raw St : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (prior : Parameters → Table) (i j : Inputs Raw)
    [DecidableEq Address] (m : ℕ)
local notation "S" => context r prior
local notation "P" => plan S i
local notation "T" => live draw reg S i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "D" => tv (viewLaw draw reg S i) (simulator draw reg S)

/-- The one-attempt experiment starts from the actual prior and samples
a new signing coin. Failure has not been conditioned away. The observation
includes the original key, signing coin, decision and cache on every path. -/
structure Presentation : Prop where
  unfiltered : (fun z => (z.1,z.2.1,(attachReplay z.2.2).1)) <$> T =ᵈ
    Sample.Setup.joint draw reg (fun R =>
      (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient P))
  accepted : Pr{let z ← T}[Profile.accepted S i z] = A
  simulation : D = Pr{let z ← T}[touched S i z]
  prior_bound : D ≤ NonceContact.fee32 m
  exact_return : Pr{let z ← T}[Profile.accepted S i z ∧ delivered S i z] = (A - D) * E
  work : completeRuns T (fun z => counter z.2.2) ≤ 4 * A
  calls : ∀ u p, IsQueryBoundP ((reg u).replayHolder P p)
    (fun a => a.isRight = true) 1

variable (size : ∀ u p, (reg u).Installed p → CacheSize (prior p) m)
    (ok : Profile.admitted reg (Profile.context r prior) i) (other : Profile.admitted reg (Profile.context r prior) j)
include size ok

theorem present : Presentation draw reg r prior i m := by
  obtain ⟨prob,d,got,cost,calls⟩ := Profile.one_show draw reg S i ok
  have price := contact_bound draw reg S i ok m size (fun _ _ _ => EvalDistEq.rfl)
  exact ⟨Profile.original draw reg S i,prob,d,d.trans_le price,got,cost,calls⟩

variable (client : Client Raw St)
    (prover : Parameters → St → Replay.Nonce32 → Replay.Prover)
    (q₁ q₂ s : ℕ) (limit : Option ℕ)
local notation "V" => install r client prover

include other

/-- One public profile. The two privacy choices share the observation's
public context. The arbitrary prover makes its own pre-nonce queries.
It need not be the honest holder and its prefix need not equal the prior
chosen in the two honest experiments. -/
theorem combine (budget : ∀ u, Sample.Budgets (reg u) V q₁ q₂ s) :
    Recovery draw reg r client prover q₁ q₂ s limit ∧
    Presentation draw reg r prior i m ∧ Presentation draw reg r prior j m ∧
    (viewLaw draw reg S i =ᵈ viewLaw draw reg S j) ∧
    (Sample.Setup.joint draw reg (fun R => Common.sampled S R i j false) =ᵈ
     Sample.Setup.joint draw reg (fun R => Common.sampled S R i j true)) := by
  refine ⟨recover draw reg r client prover q₁ q₂ s limit budget,
    present draw reg r prior i m size ok,present draw reg r prior j m size other,
    Profile.two draw reg S i j ok other,?_⟩
  apply EvalDistEq.bind_right
  intro u
  exact (Common.sampled_privacy S (reg u) i j (fun p hp =>
    ⟨ok u p hp,other u p hp⟩)).map (Prod.mk (reg u))

end DeviceBinding.SharpDate.Profile
