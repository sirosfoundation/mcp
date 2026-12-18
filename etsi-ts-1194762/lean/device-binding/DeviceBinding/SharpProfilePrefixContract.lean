-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfilePrefixView

/-! Recovery for the installed reporting client and two honest holders
with a common visible history and cache. The prefix is not an input
to key generation. No extension to adaptive presentations is used. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Prefix

variable {I Raw H : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) [DecidableEq Address] (pre : ProbComp (H × Table))
local notation "U" => scope r
local notation "T" => runs draw reg r i pre
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "Y" => accepts r i
local notation "G" => returns r i
local notation "Hot" => contact r i

local notation "Real" => realView draw reg r i pre
local notation "D" => tv Real (publicView draw reg r pre)

/-- The initial observation is retained together with the replay-erased
presentation. Thus the loss is a joint distance, before any selection
of a nonce, a successful signing call, or a cache history. -/
structure ShowLaw (m : ℕ) : Prop where
  observed : (fun z => (z.1,observe (U z.1.2) z.2)) <$> T = Real
  acceptance : Pr{let z ← T}[Y z] = A
  simulation : D = Pr{let z ← T}[Hot z]
  upper : D ≤ NonceContact.fee32 m
  delivery : Pr{let z ← T}[Y z ∧ G z] = (A - D) * E
  expected : completeRuns T (fun z => counter z.2.2.2) ≤ 4 * A
  calls : ∀ a ∈ support pre, ∀ u p, IsQueryBoundP
    ((reg u).replayHolder (plan (U a.2) i) p) (fun x => x.isRight = true) 1

variable (m : ℕ) (size : ∀ z ∈ support pre, CacheSize z.2 m)
    (ok : admitted reg (scope r (fun _ => none)) i)
    (other : admitted reg (scope r (fun _ => none)) j)
include ok size

theorem show_law : ShowLaw draw reg r i pre m := by
  obtain ⟨prob,d,cap,got,cost⟩ := release draw reg r i pre ok m size
  exact ⟨on_run draw reg r i pre,prob,d,cap,got,cost,fun z _ u =>
    (reg u).replay_calls (plan (U z.2) i)⟩

variable {St : Type} (client : Client Raw St)
    (prover : Parameters → St → Replay.Nonce32 → Replay.Prover)
    (q₁ q₂ s : ℕ) (limit : Option ℕ)

/-- Joint guarantees at one public configuration, with different
programs for the adversarial and honest experiments. Full knowledge
of the prefix is allowed in both comparisons of real holders. -/
structure Guarantees : Prop where
  recovery : Recovery draw reg r client prover q₁ q₂ s limit
  left : ShowLaw draw reg r i pre m
  right : ShowLaw draw reg r j pre m
  privacy : Real =ᵈ realView draw reg r j pre
  issuer : afterRead pre (fun t => Sample.Setup.joint draw reg
      (fun R => Common.sampled (U t) R i j false)) =ᵈ
      afterRead pre (fun t => Sample.Setup.joint draw reg
        (fun R => Common.sampled (U t) R i j true))

include other

theorem combine (budget : ∀ u, Sample.Budgets (reg u) (install r client prover) q₁ q₂ s) :
    Guarantees draw reg r i j pre m client prover q₁ q₂ s limit :=
  ⟨recover draw reg r client prover q₁ q₂ s limit budget,
    show_law draw reg r i pre m size ok,show_law draw reg r j pre m size other,
    same draw reg r i j pre ok other,both draw reg r i j pre ok other⟩

end Prefix

end DeviceBinding.SharpDate.Profile
