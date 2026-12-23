-- Adapted from SharpPmRecovery and SharpPmBinder. See NOTICE for the original copyright.
-- SPDX-License-Identifier: Apache-2.0
import Applications.BBSSharp.Family

/-! Specialization of SharpPmRecovery using the independently qualified native interfaces. -/
namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential Honest Honest.Online
variable {Raw : Type}
local notation "V" => (setting p n hash pm)
local notation "X" => (frame p n hash pm)
local notation "K" => (credential p n hash pm)
local notation "F" => (Applications.BBSSharp.linked p n hash pm)
variable (x : BLSScalar) (log : Log L Raw) (s : Saved L N D k)
theorem classifyFromSpec (accepted : Accepted p n hash pm x s.1)
    (found : Blocks.collected (V) slots s.1 s.2)
    (logged : ∀ a ∈ log, admits p pm a.input.2) :
    Delivered p n hash pm x log s ∨ Residual p n hash pm x log s := by
  obtain ⟨b,hb,pairs⟩ := found
  obtain ⟨c,f⟩ := credentials p n hash pm s.1 b pairs
  have gate := ((decision p n hash pm x _).mp accepted).2
  rcases Blocks.issuedForHolder (K) (F) x s.1.1 (auth b) (siblings b) subject values log
    (holderOf p) gate c f (wired p n hash pm s.1.1) p.layout.unique logged
    (policy p n hash pm s.1.1) with
    ⟨v,a,hit,d,ok⟩ | fresh | clash | alt
  · exact .inl ⟨b,v,a,hb,hit,d,ok⟩
  · exact .inr ⟨b,hb,.inl fresh⟩
  · obtain ⟨_,_,_,_,_,_,diff,eq⟩ := clash
    exact False.elim (diff eq)
  · exact .inr ⟨b,hb,.inr alt⟩

end DeviceBinding.SharpVec.WithPm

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
theorem recoveryFromSpec [Fintype Nonce]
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
    · refine .inr ((classifyFromSpec p _ hash pm x _ _ bad.1 found ?_).resolve_left bad.2)
      intro a mem
      obtain ⟨adm,encoded⟩ := row p x pol _ _ a ((hist r hr).1 a mem)
      rw [encoded]
      exact seed _ _ adm
    · exact .inl ⟨bad.1,found⟩
  · rw [← law.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ fun r => unsupported_miss p hash pm x encode r

end DeviceBinding.SharpVec.WithPm
