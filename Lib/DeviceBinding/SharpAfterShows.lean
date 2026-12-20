-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowBound
import DeviceBinding.SharpShowService

/-! The holder and vector must occur in a single entitled row. A genuine separate enrollment cannot supply that row. The public reporter uses the issued disclosures and the public pseudonym, with no access to either secret or log. -/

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
    (cap : ℕ)
    {Nonce : Type} [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw S)
    (encode : Nonce → PluginNonce)
    (P : Config L N D → S → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "real" => enroll p hash pm cyclic x pol m pk h a notify
local notation "sim" => (fun s t => resumption p hash pm cyclic a notify s t
  ((pol.encode ∘ m) ∘ p.layout.rev) (polynomial p pm (pol.encode ∘ m)) cap)
local notation "I" => resume p x pol client real
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "T" => Blocks.trial Keys I (P p) Settings slots q
local notation "O" => Blocks.original Keys I (P p)



local notation "R" => reporter hash pm client sim encode P q
local notation "prior" => Socket.Credential.Exposure.reads a
local notation "cost" => Socket.Credential.Exposure.charge (loss cap) 4 a

abbrev Journal (L N D k : ℕ) (Raw S : Type) :=
  Socket.Credential.Exposure.History (Entry L Raw) S (Hash L N D) FieldWord
    PluginNonce (Out L N D k)
def fresh (log : Journal L N D k Raw S) (n : Nonce) (out : Out L N D k) :=
  Socket.Credential.Exposure.Fresh Prod.fst (encode n) out.1 log.2

noncomputable def play := O
noncomputable def keep := T

variable [Fintype Nonce]
noncomputable def bound (q₁ : ℕ) :=
  ((q₁ + prior + 4*a.length : ℕ) : ℝ≥0∞) / Fintype.card Nonce +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
    (risk p hash pm x pol client sim encode P q + cost q₁)

variable (setup : Setup p x) (ok : Admissible p pol m pk h)
    (extra : Extra p pm (pol.encode ∘ m)) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (limited : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
local notation "price" => bound p hash pm cyclic x pol m a notify cap client encode P q q₁

include setup ok extra seed inj hq limited hs in
theorem afterShows :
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
    attribution p hash pm x pol client real sim encode P q seed inj q₁
      ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq)
      (fun st n => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (limited st n))
      s hs (q₁ + prior + 4*a.length)
      (fun st t sz _ hz => (size p hash pm cyclic x pol m pk h a notify st t q₁ sz hz).2.1)
      (cost q₁) (fun st t sz => comparison p hash pm cyclic x pol m pk h a notify st t
        setup ok extra cap q₁ sz)
  refine ⟨law,?_,miss,(prEvent_mono _ _ _ (fun _ z => z.2)).trans miss,
    (prEvent_mono _ _ _ (fun _ z => z.2)).trans (noneSupported.trans miss),calls,effort⟩
  intro r hr
  obtain ⟨log,z,hz,y,hy,eq⟩ := history p hash pm x pol client real encode P q s hs hr
  have sz := Tagged.start_size p x pol client q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq) hz
  obtain ⟨d,hd,hit,_⟩ := (size p hash pm cyclic x pol m pk h a notify z.1 z.2.1 q₁ sz hy).2.2
  exact ⟨log,d,hd,by rw [eq]; exact hit⟩

end DeviceBinding.SharpVec.WithPm.Exposure
