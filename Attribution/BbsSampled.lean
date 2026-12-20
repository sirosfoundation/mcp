-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.BbsPricing

/-! Interleaved BBS with one issuer draw before the first step. The key
index on each observation is available for scoring. The strategy and
reporter operate on public registrations and the charged interfaces. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open AcceptedTranscript.G9.Sampled

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (nd : ∀ y, e y p.bp₂ = 0 → y = 0)
  {n : ℕ} (W : ∀ i : Installation, i.Strategy n) (cap : Port.Caps) (q : ℕ)

local notation "Pub" => Installation.sampledProgram e W cap q (data p) (scope p)
local notation "SK" => Key p
local notation "A_" v:arg => Installation.Strategy.prover (W (data v))
local notation "sched_" v:arg => Installation.Strategy.schedule (W (data v)) cap

noncomputable def keptAt (k : SK) :
    ProbComp ((Audit n × Original (install p k) ×
      ExtOut Submitted (BbsDatePm.ScalarProofs ((registered (install p k)).ports e))) × ℕ) :=
  retained e (install p k) nd (A_ (install p k)) (sched_ (install p k)) q
noncomputable def sentAt (k : SK) : ProbComp (Audit n × Original (install p k)) :=
  submitted e (install p k) nd (A_ (install p k)) (sched_ (install p k))

variable (d : ProbComp (Key p))
local notation "T" => IssuerDraw.retained d (keptAt e p nd W cap q)
local notation "O" => IssuerDraw.observed d (sentAt e p nd W cap)
local notation "Cost" => sampledCost e p nd W cap q d

def limited :=
  ∀ (k : SK) st j,
    IsQueryBoundP ((A_ (install p k)).phase2 st j) (· matches .inr _) q

/-- Full output and successful-record accounting, including fresh submissions.
Every probability here includes refusal and all previous shows. -/
def SampledGuarantees : Prop :=
  ((fun r => (⟨r.1.1,r.1.2.1,r.1.2.2.1⟩ :
    Σ k : SK, Audit n × Original (install p k))) <$> T =ᵈ O) ∧
  (∀ z ∈ support O, recorded e (install p z.1) nd z.2) ∧
  (Pr{let z ← T}[passes e (install p z.1.1) nd z.1.2.2.1 ∧
    ¬ Recovered e (install p z.1.1) nd z.1.2.2] ≤ Cost) ∧
  (Pr{let z ← O}[passes e (install p z.1) nd z.2.2 ∧
    ¬ explained e (install p z.1) nd z.2.2] ≤ Cost) ∧
  (Pr{let z ← O}[fresh (install p z.1) z.2.1 z.2.2 ∧
    passes e (install p z.1) nd z.2.2 ∧ ¬ explained e (install p z.1) nd z.2.2] ≤ Cost) ∧
  (∀ k : SK, Installation.client e W cap q (data (install p k)) = Pub k.publicKey) ∧
  (∀ pk, IsQueryBoundP (Pub pk) (fun u => u.isRight = true)
    (cap.issues + cap.corruptions + 1)) ∧
  (∀ k : SK, before e (install p k) (sched_ (install p k)) ≤
    maximum (install p k) (sched_ (install p k))) ∧
  (expRuns T ≤ (q : ℝ≥0∞) + 4) ∧
  (∀ (k : SK) st (t : Table),
    expRuns (BbsShows.read e (registered (install p k)) (A_ (install p k)) q (st,t)) ≤
      (q : ℝ≥0∞) + 4)

theorem afterInterleavedDraw (limit : limited p W q) :
    SampledGuarantees e p nd W cap q d := by
  have H := fun k : SK => afterInterleaved e (install p k) nd (A_ (install p k))
    (sched_ (install p k)) q (limit k)
  have pay := average_price e p nd W cap q d
  refine ⟨IssuerDraw.original d (keptAt e p nd W cap q) (sentAt e p nd W cap)
      (fun _ z => (z.1,z.2.1)) (fun k => (H k).1),?_,?_,?_,?_,
    program_at e p W cap q, Installation.sampled_calls e W cap q _ _,
    fun k => (H k).2.2.2.2.2.2.1, IssuerDraw.runs d (keptAt e p nd W cap q) _
      (fun k => (H k).2.2.2.2.2.2.2.1),fun k => (H k).2.2.2.2.2.2.2.2⟩
  · intro z hz
    rw [IssuerDraw.observed,mem_support_bind_iff] at hz
    obtain ⟨k,_,hk⟩ := hz
    rw [support_map] at hk
    obtain ⟨w,hw,rfl⟩ := hk
    exact (H k).2.1 w hw
  · exact (IssuerDraw.retained_le d (keptAt e p nd W cap q)
      (fun k z => passes e (install p k) nd z.2.1 ∧ ¬ Recovered e (install p k) nd z.2)
      _ (fun k => (H k).2.2.1)).trans pay
  · exact (IssuerDraw.observed_le d (sentAt e p nd W cap)
      (fun k z => passes e (install p k) nd z.2 ∧ ¬ explained e (install p k) nd z.2)
      _ (fun k => (H k).2.2.2.1)).trans pay
  · exact (IssuerDraw.observed_le d (sentAt e p nd W cap)
      (fun k z => fresh (install p k) z.1 z.2 ∧ passes e (install p k) nd z.2 ∧
        ¬ explained e (install p k) nd z.2) _ (fun k => (H k).2.2.2.2.1)).trans pay

/-- The uniform draw needs a domain at every possible nonzero issuer.
The general theorem also applies to an arbitrary law on configured keys. -/
theorem afterInterleavedSampled (total : TotalDomain (registered p).setup)
    (limit : limited p W q) :
    let draw := uniformIssuer (registered p).setup p.bp_ne total
    (ConfiguredBbsSigningKey.scalar <$> draw =
      Subtype.val <$> Signing.sampleSigningKey BLSScalar) ∧
    SampledGuarantees e p nd W cap q draw :=
  ⟨uniform_scalar _ _ _,afterInterleavedDraw e p nd W cap q _ limit⟩

end DeviceBinding.BbsShows.Mixed
