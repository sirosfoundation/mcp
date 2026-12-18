-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRowSupported
import DeviceBinding.SharpPrivacyFixedSampled

/-! Strictly positive real contact in the unconditioned sampled-issuer
experiment. The distance is to the specific suppressing simulator.
The two legitimate real observations themselves still agree in law. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Sampled Honest.Online
namespace Row

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)
local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 m
local notation "W" => Fixture.tag b
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
variable [DecidableEq Address]
local notation "S" => scope b hash m word
local notation "T" => initial b hash m word

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

/-- At issuer one retain the public parameters, the actual release and
the nonce matching the prior cell. -/
theorem one_supported :
    ∃ z ∈ support (realAt S R I 1), z.params = P ∧
      z.outcome.1 = some N ∧ Exact.detected S z := by
  obtain ⟨hp,hq⟩ := PairTest.unchanged_at_one b
  have swap (p : Parameters) (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
      (policy : Honest.Policy ℕ) (ep : p = P) (eq : policy = Honest.fixturePolicy) :
      ∃ z ∈ support (view p D hash 1 <$>
        Honest.trial p D hash cyclic 1 policy 1 b.g 1 (nonce p) T),
        z.1 = some N ∧ Exact.contact p D hash T z := by
    subst p policy
    exact signing_contact b hash m word
  obtain ⟨z,hz,hn,hit⟩ := swap ((R).parameters 1) (R).cyclic _ hp hq
  rw [support_map] at hz
  obtain ⟨trial,ht,rfl⟩ := hz
  refine ⟨fromTrial S R 1 trial,?_,hp,hn,hit⟩
  rw [realAt,support_map]
  exact ⟨trial,ht,rfl⟩

theorem sampled_supported :
    ∃ z ∈ support (real S R I), z.params = P ∧
      z.outcome.1 = some N ∧ Exact.detected S z := by
  obtain ⟨z,hz,h⟩ := one_supported b hash m word
  refine ⟨z,?_,h⟩
  rw [real_law,mem_support_bind_iff]
  exact ⟨1,mem_support_uniformSample _,hz⟩

theorem positive :
    0 < tv (real S R I) (simulated S R) := by
  have ok := fun p hp => (plans b hash m word p hp).1
  rw [(Exact.one_show S R I ok).exact_tv]
  obtain ⟨z,hz,_,_,hit⟩ := sampled_supported b hash m word
  exact (prEvent_pos_iff _ _).mpr ⟨z,hz,hit⟩

open Keyed.Live

theorem live_positive :
    0 < Pr{let z ← (R).sampled ((R).replayHolder (plan S I))}[Touched R (plan S I) z] ∧ Pr{let z ← (R).sampled ((R).replayHolder (plan S I))}[Touched R (plan S I) z] ≤ (1 : ℝ≥0∞) / (2^256 * (blsOrder : ℝ≥0∞)^3) := by
  have ok := fun p hp => (plans b hash m word p hp).1
  have upper := (nonce32_contact S R I ok 1 (fun _ _ => size b hash m word)
    (fun _ _ => EvalDistEq.rfl)).2
  rw [Nat.cast_one] at upper
  refine ⟨?_,upper⟩
  rw [← contact_tv S R I ok]
  exact positive b hash m word

theorem same_touch :
    Pr{let z ← (R).sampled ((R).replayHolder (plan S I))}[Touched R (plan S I) z] = Pr{let z ← (R).sampled ((R).replayHolder (plan S J))}[Touched R (plan S J) z] ∧ 0 < Pr{let z ← (R).sampled ((R).replayHolder (plan S J))}[Touched R (plan S J) z] := by
  have cov := plans b hash m word
  have left := fun p hp => (cov p hp).1
  have right := fun p hp => (cov p hp).2
  have law := FixedPrior.sampled_two S R I J cov
  have eq : Pr{let z ← (R).sampled ((R).replayHolder (plan S I))}[Touched R (plan S I) z] = Pr{let z ← (R).sampled ((R).replayHolder (plan S J))}[Touched R (plan S J) z] := by
    rw [← contact_tv S R I left,← contact_tv S R J right,
      (Exact.one_show S R I left).exact_tv,(Exact.one_show S R J right).exact_tv]
    exact law.prEvent_eq _
  exact ⟨eq,lt_of_lt_of_eq (live_positive b hash m word).1 eq⟩

end Row
end DeviceBinding.SharpDate.Privacy
