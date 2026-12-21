-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.TwoSlots
import Holders.Sampled
import Attribution.KeyedSix

/-! Sampled-key overlapping DATE and pseudonym with registered holders.
A single eligible holder draw supports two different records. -/
namespace DeviceBinding.DateComparison.Six.Sharp.Group
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn
variable (p : Parameters)
variable [DecidableEq (SharpVec.Address 6 2 1)] {n users : ℕ} {S : Type}
    (w : Config 6 2 1 → (Fin n → Fin users) × List (Mixed.Group.Action 6 2 1 2 n users BLSScalar S) × S) (cap : MultiUser.Port.Caps)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q : ℕ)
local notation "Reg" => registration p
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
local notation "Client" => program Reg H F w cap packed P q
local notation "Bound" => Guarantees Reg H F w cap packed P q

noncomputable def fromPublic (a : Mixed.Group.Schedule 6 2 1 2 n users BLSScalar S)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2)) (q : ℕ)
    (digest : ByteArray → BindingDigest) (scope : Octets)
    (params : Config 6 2 1) (pm : PolynomialPseudonymPortConfig 2 2)
    (cyc : Function.Bijective (fun v : BLSScalar => v • params.bases.pg.Y1)) :=
  Mixed.Group.reporter params (publicHash digest scope) pm cyc policy a packed P q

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
    same_reporter p w cap P q, Mixed.Group.Drawn.calls Reg H F w cap packed P q⟩

theorem afterInterleavedSixSampledSplit
    (limit : ∀ (u : BLSScalarˣ) st j,
      IsQueryBoundP (P (install p u) st j) (· matches .inr _) q) :
    SixBudget p w cap P q (separateScores Reg H F w cap packed P q) :=
  ⟨afterInterleavedSampledSplit Reg H F w cap packed P q (seeds p)
    (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun u st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limit u st j)),
    same_reporter p w cap P q, Mixed.Group.Drawn.calls Reg H F w cap packed P q⟩

variable (u : BLSScalarˣ)
local notation "C" => install p u
theorem sampled_feasible :
    0 < Pr{let v ← DeviceBinding.SharpVec.Honest.Online.keys}[v = u] ∧
    (install p u).domain = context (install p u).issuer ∧
    (install p u).bases.issuerBase ≠ (install p u).bases.holderBase ∧
    Setup C u ∧ AdmitsSeeds C F policy ∧
    ∃ (m w : Record) (v : BLSScalarˣ) (r s : Signature), m 1 ≠ w 1 ∧
      let fresh : Mixed.Group.Memory 2 1 Events := Mixed.Group.initial [] 2
      let pk := v.val • (C).bases.holderBase
      let b := Mixed.Group.insertKey fresh.accounts 0 v
      0 < Pr{let z ← Mixed.Group.prepare C F policy own fresh (.register 0)}[z = (.skip,⟨[],b,.publish pk⟩)] ∧
      allowed C F policy (item p v m) ∧ allowed C F policy (item p v w) ∧
      0 < Pr{let y ← Mixed.sign C u policy (item p v m)}[y = some r] ∧
      0 < Pr{let y ← Mixed.sign C u policy (item p v w)}[y = some s] := by
  refine ⟨(prEvent_pos_iff _ _).mpr ⟨u,?_,rfl⟩,(key_context p u).2.1,
    (key_context p u).2.2,(key_context p u).1,seeds p u,?_⟩
  · unfold DeviceBinding.SharpVec.Honest.Online.keys
    let : SampleableType BLSScalarˣ := SampleableType.ofFintype _
    exact mem_support_uniformSample _
  obtain ⟨m,w,v,r,s,ne,draw,_,_,a,b,R,S'⟩ := both_registered p u
  exact ⟨m,w,v,r,s,ne,(prEvent_pos_iff _ _).mpr ⟨_,draw,rfl⟩,a,b,
    (prEvent_pos_iff _ _).mpr ⟨_,R,rfl⟩,(prEvent_pos_iff _ _).mpr ⟨_,S',rfl⟩⟩

end DeviceBinding.DateComparison.Six.Sharp.Group
