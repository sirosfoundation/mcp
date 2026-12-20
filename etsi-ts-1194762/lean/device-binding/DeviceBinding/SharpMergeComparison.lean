-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpAfterShows

/-! The retained real experiment does not depend on the comparison client. Use an arbitrary ideal continuation with a uniform comparison fee and score the provider on this very client. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Show SignatureRetry DeviceBinding.DatePm
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]
variable (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
    (m : Fin L → Raw) (pk : BlsG1) (h : BLSScalar)
    {S : Type} (a : Steps L N D k S) (notify : S → Bool → S)
    (ideal : S → Tbl L N D → ProbComp (S × Tbl L N D)) (δ : ℝ≥0∞)
    {Nonce : Type} [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw S)
    (encode : Nonce → PluginNonce)
    (P : Config L N D → S → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "real" => enroll p hash pm cyclic x pol m pk h a notify
local notation "R" => reporter hash pm client ideal encode P q
local notation "prior" => Socket.Credential.Exposure.reads a
variable [Fintype Nonce]
noncomputable def withFee (q₁ : ℕ) :=
  ((q₁ + prior + 4*a.length : ℕ) : ℝ≥0∞) / Fintype.card Nonce +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
    (risk p hash pm x pol client ideal encode P q + δ)

variable (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (limited : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
local notation "price" => withFee p hash pm x pol a ideal δ client encode P q q₁
local notation "T" => keep p hash pm cyclic x pol m pk h a notify client encode P q
local notation "O" => play p hash pm cyclic x pol m pk h a notify client encode P

include seed inj hq limited hs in
theorem afterComparison (cmp : ∀ s t, CacheSize t q₁ →
    Session.tv (Prod.snd <$> real s t) (ideal s t) ≤ δ) :
    (Blocks.project <$> T =ᵈ O) ∧
    (∀ r ∈ support T, History p x pol client s r.1.1.2 ∧
      ∃ d ∈ support ($ᵗ BLSScalar), r.1.1.1.1 = (Honest.issue p x pol m pk d).toList) ∧
    Pr{let r ← T}[Miss p hash pm x encode (erase r)] ≤ price ∧
    Pr{let r ← T}[fresh encode r.1.1.1 r.1.2.1 r.1.2.2.1 ∧
      Miss p hash pm x encode (erase r)] ≤ price ∧
    Pr{let z ← O}[fresh encode z.1.1 z.2.1 z.2.2 ∧
      Unsupported p hash pm x encode (z.1.2,z.2)] ≤ price ∧
    IsQueryBoundP (R p) (fun u => u.isRight = true) s ∧
    expRuns T ≤ (q : ℝ≥0∞) + 9 := by
  obtain ⟨law,miss,noneSupported,calls,effort⟩ :=
    attribution p hash pm x pol client real ideal encode P q seed inj q₁
      ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq)
      (fun st n => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (limited st n))
      s hs (q₁ + prior + 4*a.length)
      (fun st t sz _ hz => (size p hash pm cyclic x pol m pk h a notify st t q₁ sz hz).2.1)
      δ cmp
  refine ⟨law,?_,miss,(prEvent_mono _ _ _ (fun _ z => z.2)).trans miss,
    (prEvent_mono _ _ _ (fun _ z => z.2)).trans (noneSupported.trans miss),calls,effort⟩
  intro r hr
  obtain ⟨log,z,hz,y,hy,eq⟩ := history p hash pm x pol client real encode P q s hs hr
  have sz := Tagged.start_size p x pol client q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq) hz
  obtain ⟨d,hd,hit,_⟩ := (size p hash pm cyclic x pol m pk h a notify z.1 z.2.1 q₁ sz hy).2.2
  exact ⟨log,d,hd,by rw [eq]; exact hit⟩

end DeviceBinding.SharpVec.WithPm.Exposure
