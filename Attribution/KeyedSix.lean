-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.KeyedSplit
import DeviceBinding.SharpMixInstall

/-! Six signed coordinates. Both the budgets and the separated probabilities
refer to the public reporter of the original interleaved installation. -/
namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
variable [DecidableEq (SharpVec.Address 6 2 1)]
    {n : ℕ} {S : Type} (a : Mixed.Schedule 6 2 1 2 n BLSScalar S)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q : ℕ)
local notation "K" => Mixed.retained C H F p.cyclic u policy a packed P q
local notation "O" => Mixed.original C H F p.cyclic u policy a packed P
local notation "publicR" => (fromPublic a P q p.digest (TripleProfile.scope p) C F p.cyclic)
local notation "price" => Mixed.splitBound C H F p.cyclic u policy a packed q publicR

theorem afterInterleavedSixSplit
    (limited : ∀ st j, IsQueryBoundP (P C st j) (· matches .inr _) q) :
    (Blocks.project <$> K =ᵈ O) ∧
    (∀ z ∈ support O, z.1.2 = Mixed.rows C policy z.1.1.2 ∧
      MultiUser.Proven (Mixed.sign C u policy) z.1.1.2 ∧
      ∀ r ∈ z.1.2, Logged C u policy r.raw r.input.1 r) ∧
    Pr{let z ← K}[Miss C H F u packed (Exposure.erase z)] ≤ price ∧
    Pr{let z ← O}[Unsupported C H F u packed (z.1.2,z.2)] ≤ price ∧
    Pr{let z ← O}[Mixed.freshFinal packed z.1.1 z.2.1 z.2.2 ∧
      Unsupported C H F u packed (z.1.2,z.2)] ≤ price ∧
    IsQueryBoundP publicR (fun w => w.isRight = true) (a.cap.issues + a.cap.corruptions) ∧
    before C H F p.cyclic u policy a ≤ maximum a ∧
    expRuns K ≤ (q : ℝ≥0∞) + 9 ∧
    (∀ st t j, expRuns (Blocks.attempts (setting C (packed j) H F) slots
      (key C (packed j) H F) t (P C st j) q) ≤ (q : ℝ≥0∞) + 9) :=
  Mixed.afterInterleavedSplit C H F p.cyclic u policy a packed P q
    (key_context p u).1 (seeds p u) (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limited st j))

/-- The installation assumptions are inhabited for every issuer draw. An
actual controller draw reaches a live, admitted overlapping record and the
issuer returns a tag with positive probability on this same input. -/
theorem split_feasible :
    Setup C u ∧ AdmitsSeeds C F policy ∧
    ∃ (m : Record) (v : BLSScalarˣ) (z : Memory 1 Unit) (r : Signature),
      m 1 = 1 ∧ m 2 ≠ m 1 ∧
      let i : Item 6 BLSScalar := (v.val,v.val • (C).bases.holderBase,m)
      0 < Pr{let w ← prepare C F policy (⟨(),fun _ => none,none⟩ : Memory 1 Unit) (.reserve 0 m)}[w = (.reserve 0 i,z)] ∧
      z.privateKeys 0 = some v ∧ allowed C F policy i ∧
      0 < Pr{let y ← Mixed.sign C u policy i}[y = some r] := by
  obtain ⟨m,v,z,r,one,diff,draw,holderKey,ok,issued⟩ := liveDraw p u
  exact ⟨(key_context p u).1,seeds p u,m,v,z,r,one,diff,
    (prEvent_pos_iff _ _).mpr ⟨_,draw,rfl⟩,holderKey,ok,
    (prEvent_pos_iff _ _).mpr ⟨_,issued,rfl⟩⟩

end DeviceBinding.DateComparison.Six.Sharp
