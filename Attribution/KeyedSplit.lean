-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.KeyedEvents
import DeviceBinding.SharpMixTerms

/-! Separate marginal costs on the same public signing client. A single
execution supplies all five tests. No additional call or replay is made. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
variable [DecidableEq (Address L N D)] {n : ℕ} {S T : Type}
    [SampleableType T] (a : Schedule L N D k n Raw S)
    (encode : T → PluginNonce)
    (P : Config L N D → S → T →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

variable (Z : ProbComp (Scored L N D k T Raw))

noncomputable def localLoss : ℝ≥0∞ :=
  Pr{let z ← Z}[OpeningConflict p hash pm encode z] +
  Pr{let z ← Z}[DateException p hash encode z]

noncomputable def coreExceptions : ℝ≥0∞ :=
  Pr{let z ← Z}[IssuerException p hash pm encode z] +
  Pr{let z ← Z}[NumeratorException p hash pm encode z]

noncomputable def splitLoss : ℝ≥0∞ :=
  Pr{let z ← Z}[PairForgery p hash pm x encode z] +
    (localLoss p hash pm encode Z + coreExceptions p hash pm encode Z)

omit [DecidableEq (Address L N D)] [SampleableType T] in
theorem five_tests (setup : Setup p x) :
    Pr{let z ← Z}[ProviderWin p hash pm x encode z] ≤ splitLoss p hash pm x encode Z := by
  refine (prEvent_congr Z _ _ (fun z => provider_iff p hash pm x encode z setup)).le.trans ?_
  exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) (prEvent_or_le _ _ _))))

variable [Fintype T]
local notation "Client" => reporter p hash pm cyclic pol a encode P q
local notation "Pay" => fee p hash pm cyclic x pol a

/-- All five probabilities are over the same signing game. Its log is not
an input to the client. The contact and refusal allowance is paid once. -/
noncomputable def splitBound (report : OracleComp (SignerSpec L Raw) (T × Saved L N D k)) :=
  ((space a) : ℝ≥0∞) / Fintype.card T +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
    (splitLoss p hash pm x encode (Honest.Online.challenge p x pol (fun _ => report)) + Pay)

local notation "Cost" => splitBound p hash pm cyclic x pol a encode q Client
theorem bound_le_split (setup : Setup p x) :
    bound p hash pm cyclic x pol a encode P q ≤ Cost :=
  add_le_add le_rfl (add_le_add (five_tests p hash pm x encode _ setup) le_rfl)

local notation "RunT" => retained p hash pm cyclic x pol a encode P q
local notation "Orig" => original p hash pm cyclic x pol a encode P
local notation "Fails" => Miss p hash pm x encode
local notation "UnsupportedAt" => Unsupported p hash pm x encode
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "Keys" => (fun t => key p (encode t) hash pm)
open Exposure (erase)

theorem afterInterleavedSplit (setup : Setup p x) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode)
    (limited : ∀ st j, IsQueryBoundP (P p st j) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    (∀ z ∈ support Orig, z.1.2 = rows p pol z.1.1.2 ∧ MultiUser.Proven (sign p x pol) z.1.1.2 ∧
      ∀ r ∈ z.1.2, Logged p x pol r.raw r.input.1 r) ∧
    Pr{let z ← RunT}[Fails (erase z)] ≤ Cost ∧
    Pr{let z ← Orig}[UnsupportedAt (z.1.2,z.2)] ≤ Cost ∧
    Pr{let z ← Orig}[freshFinal encode z.1.1 z.2.1 z.2.2 ∧ UnsupportedAt (z.1.2,z.2)] ≤ Cost ∧
    IsQueryBoundP Client (fun u => u.isRight = true) (a.cap.issues + a.cap.corruptions) ∧
    before p hash pm cyclic x pol a ≤ maximum a ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 ∧
    (∀ st t j, expRuns (Blocks.attempts (Settings j) slots (Keys j) t (P p st j) q) ≤
      (q : ℝ≥0∞) + 9) := by
  obtain ⟨law,hist,miss,none,fresh,calls,prior,cost,allcost⟩ :=
    afterInterleaved p hash pm cyclic x pol a encode P q setup seed inj limited
  have B := bound_le_split p hash pm cyclic x pol a encode P q setup
  exact ⟨law,hist,miss.trans B,none.trans B,fresh.trans B,calls,prior,cost,allcost⟩

end DeviceBinding.SharpVec.WithPm.Mixed
