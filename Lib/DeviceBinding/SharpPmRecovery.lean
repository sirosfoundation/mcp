-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmPrefix

/-! Quantitative composition on the shared four-role table. The remaining
term scores the actual public reporting client. Its output contains no
private signer information. The log stays with the challenger. -/

namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential Honest Honest.Online OracleComp OracleSpec ENNReal
variable {Raw St Nonce : Type}
    (x : BLSScalar) (pol : Policy L Raw)
    [DecidableEq (Hash L N D)] [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw St)
    (encode : Nonce → PluginNonce)
    (P : Config L N D → St → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "I" => Tagged.start p x pol client
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "T" => Blocks.trial Keys I (P p) Settings slots q
local notation "O" => Blocks.original Keys I (P p)

local notation "R" => reporter hash pm client encode P q

def ProviderWin (z : (Nonce × Saved L N D k) × Log L Raw) : Prop :=
  Residual p (encode z.1.1) hash pm x z.2 z.1.2

noncomputable def allowance :=
  Pr{let z ← challenge p x pol R}[ProviderWin p hash pm x encode z]

def Supported (log : Log L Raw) (t : Nonce) (z : WithPm.Out L N D k) : Prop :=
  ∃ (a : Entry L Raw) (v : Credential.Vector BLSScalar L (scheme p).Auth)
      (f : (frame p (encode t) hash pm).Results), a ∈ log ∧
    a.input.1 = holderOf p v.witness ∧ a.input.2 = v.values ∧
    (frame p (encode t) hash pm).JointWitness x z.1 v f

def Miss (r : Run L N D k Raw Nonce) : Prop :=
  Accepted p (encode r.1.2.1) hash pm x r.1.2.2.1 ∧
    ¬ Delivered p (encode r.1.2.1) hash pm x r.1.1 r.1.2.2

def Unsupported (z : Log L Raw × Nonce × WithPm.Out L N D k) : Prop :=
  Accepted p (encode z.2.1) hash pm x z.2.2 ∧ ¬ Supported p hash pm x encode z.1 z.2.1 z.2.2

omit [DecidableEq (Hash L N D)] [SampleableType Nonce] in
theorem unsupported_miss (r : Run L N D k Raw Nonce)
    (h : Unsupported p hash pm x encode (Blocks.project r)) :
    Miss p hash pm x encode r := by
  refine ⟨h.1,?_⟩
  rintro ⟨b,v,a,_,hit,_,joint⟩
  exact h.2 ⟨a,v,_,hit.2.2.1,hit.2.2.2.1,hit.2.2.2.2,joint⟩

def AdmitsSeeds : Prop :=
  ∀ m h, pol.admits m h = true → admits p pm (pol.encode ∘ m)

theorem qualifiedRecovery [Fintype Nonce]
    (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    (Blocks.project <$> T =ᵈ O) ∧
    (∀ r ∈ support T, History p x pol client s r.1.1) ∧
    Pr{let r ← T}[Miss p hash pm x encode r] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        allowance p hash pm x pol client encode P q ∧
    Pr{let z ← O}[Unsupported p hash pm x encode z] ≤
      Pr{let r ← T}[Miss p hash pm x encode r] ∧
    IsQueryBoundP (R p) (fun u => u.isRight = true) s ∧
    expRuns T ≤ (q : ℝ≥0∞) + 9 := by
  obtain ⟨law,fee,cost⟩ := replay p hash pm x pol client encode P q inj q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq)
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (bound st n))
  have hist := fun r (h : r ∈ support T) => history p hash pm x pol client encode P q s hs h
  refine ⟨law,hist,?_,?_,calls p hash pm client encode P q s hs,cost⟩
  · rw [allowance,report_law,prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add fee le_rfl))
    intro r hr bad
    by_cases found : Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2
    · refine .inr ((classify p _ hash pm x _ _ bad.1 found ?_).resolve_left bad.2)
      intro a mem
      obtain ⟨adm,encoded⟩ := row p x pol _ _ a ((hist r hr).1 a mem)
      rw [encoded]
      exact seed _ _ adm
    · exact .inl ⟨bad.1,found⟩
  · rw [← law.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ fun r => unsupported_miss p hash pm x encode r

end DeviceBinding.SharpVec.WithPm
