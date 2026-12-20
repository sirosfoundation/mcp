-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.KeyedSampled
import Attribution.KeyedSix

/-! Six signed positions. The issuer is drawn once before any step. Each
program sees the public configuration. The recorded holder and vector
must match the same successful entitled row at that issuer. -/
namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open DeviceBinding.SharpVec.WithPm.Mixed.Drawn
variable (p : Parameters)
variable [DecidableEq (SharpVec.Address 6 2 1)] {n : ℕ} {S : Type}
    (w : Config 6 2 1 → List (Action 6 2 1 2 n BLSScalar S) × S) (cap : MultiUser.Port.Caps)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q : ℕ)
local notation "Reg" => registration p
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
local notation "Client" => program Reg H F w cap packed P q
local notation "Bound" => Guarantees Reg H F w cap packed P q

/-- This entry point needs only a public registration, digest, scope,
pseudonym configuration and the strategy. Arbitrary input configurations
are projected to their issuer point before rebuilding the application. -/
noncomputable def sampleReporter (r : Registration 6 2 1 BLSScalar)
    (digest : ByteArray → BindingDigest) (scope : Octets)
    (pm : PolynomialPseudonymPortConfig 2 2) (c : Config 6 2 1) :=
  let v := r.forIssuer c.issuer
  fromPublic (schedule w cap v) P q digest scope v pm r.cyclic

local notation "Client₆" => sampleReporter w cap P q Reg (Parameters.digest p) (TripleProfile.scope p) F

theorem same_reporter : Client₆ = Client := rfl

theorem same_sampled : (registration p).sampled Client₆ = (registration p).sampled Client :=
  congrArg (registration p).sampled (same_reporter p w cap P q)

def SixBudget (term : ℝ≥0∞) :=
  Bound term ∧ Client₆ = Client ∧
  (∀ c, IsQueryBoundP (Client₆ c) (fun u => u.isRight = true)
    (cap.issues + cap.corruptions))

theorem afterInterleavedSixSampled
    (limit : ∀ (u : BLSScalarˣ) st j,
      IsQueryBoundP (P (install p u) st j) (· matches .inr _) q) :
    SixBudget p w cap P q (bundled Reg H F w cap packed P q) :=
  ⟨afterInterleavedSampled Reg H F w cap packed P q (seeds p)
    (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun u st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limit u st j)),
    same_reporter p w cap P q, Drawn.calls Reg H F w cap packed P q⟩

theorem afterInterleavedSixSampledSplit
    (limit : ∀ (u : BLSScalarˣ) st j,
      IsQueryBoundP (P (install p u) st j) (· matches .inr _) q) :
    SixBudget p w cap P q (separateScores Reg H F w cap packed P q) :=
  ⟨afterInterleavedSampledSplit Reg H F w cap packed P q (seeds p)
    (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun u st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limit u st j)),
    same_reporter p w cap P q, Drawn.calls Reg H F w cap packed P q⟩

variable (u : BLSScalarˣ)
local notation "C" => install p u
theorem sampled_feasible :
    0 < Pr{let v ← DeviceBinding.SharpVec.Honest.Online.keys}[v = u] ∧
    (install p u).domain = context (install p u).issuer ∧
    (install p u).bases.issuerBase ≠ (install p u).bases.holderBase ∧
    Setup C u ∧ AdmitsSeeds C F policy ∧
    ∃ (m : Record) (v : BLSScalarˣ) (z : Memory 1 Unit) (r : Signature),
      m 1 = 1 ∧ m 2 ≠ m 1 ∧
      let i : Item 6 BLSScalar := (v.val,v.val • (C).bases.holderBase,m)
      0 < Pr{let w ← prepare C F policy (⟨(),fun _ => none,none⟩ : Memory 1 Unit) (.reserve 0 m)}[w = (.reserve 0 i,z)] ∧
      z.privateKeys 0 = some v ∧ allowed C F policy i ∧
      0 < Pr{let y ← Mixed.sign C u policy i}[y = some r] := by
  refine ⟨(prEvent_pos_iff _ _).mpr ⟨u,?_,rfl⟩,(key_context p u).2.1,
    (key_context p u).2.2,split_feasible p u⟩
  unfold DeviceBinding.SharpVec.Honest.Online.keys
  let : SampleableType BLSScalarˣ := SampleableType.ofFintype _
  exact mem_support_uniformSample _

end DeviceBinding.DateComparison.Six.Sharp
