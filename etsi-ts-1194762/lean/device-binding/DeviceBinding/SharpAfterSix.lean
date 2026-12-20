-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowSix

/-! A six-scalar instantiation after adaptive presentations. The public program has the fixed disclosure, pseudonym and issuer parameters. Both challenges and the complete signing cap remain in the statement. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open SharpVec.WithPm.Exposure
variable (p : Parameters) (u : BLSScalarˣ) (M : Record)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
variable [DecidableEq (SharpVec.Address 6 2 1)]
    {S : Type} (a : Steps 6 2 1 2 S) (notify : S → Bool → S) (cap : ℕ)
    (client : Tagged.Wallet (Hash 6 2 1) 6 2 1 BLSScalar S)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q q₁ s : ℕ)
local notation "K" => keep C H F p.cyclic u policy M (publicHolder p M) (holder p M)
    a notify client packed P q
local notation "O" => play C H F p.cyclic u policy M (publicHolder p M) (holder p M)
    a notify client packed P
local notation "price" => bound C H F p.cyclic u policy M a notify cap client packed P q q₁
local notation "publicR" => reporter H F client
    (fun s t => resumption C H F p.cyclic a notify s t (fun _ => M 0)
      (Show.polynomial C F M) cap) packed P q

theorem afterFamilyShows (r : (DatePm.Ordered.ps p).Ready M)
    (hq : IsQueryBoundP (client C) (· matches .inl (.inr _)) q₁)
    (limited : ∀ st n, IsQueryBoundP (P C st n) (· matches .inr _) q)
    (hs : IsQueryBoundP (client C) (fun u => u.isRight = true) s) :
    (Blocks.project <$> K =ᵈ O) ∧
    (∀ z ∈ support K, History C u policy client s z.1.1.2 ∧
      ∃ d ∈ support ($ᵗ BLSScalar), z.1.1.1.1 = (Honest.issue C u policy M (publicHolder p M) d).toList) ∧
    Pr{let z ← K}[Miss C H F u packed (erase z)] ≤ price ∧
    Pr{let z ← K}[fresh packed z.1.1.1 z.1.2.1 z.1.2.2.1 ∧
      Miss C H F u packed (erase z)] ≤ price ∧
    Pr{let z ← O}[fresh packed z.1.1 z.2.1 z.2.2 ∧
      Unsupported C H F u packed (z.1.2,z.2)] ≤ price ∧
    IsQueryBoundP (publicR C) (fun u => u.isRight = true) s ∧
    expRuns K ≤ (q : ℝ≥0∞) + 9 := by
  obtain ⟨adm,extra⟩ := ready p u M r
  exact afterShows C H F p.cyclic u policy M (publicHolder p M) (holder p M)
    a notify cap client packed P q (key_context p u).1 adm extra (seeds p u)
    (fun _ _ h => packed_injective (congrArg Subtype.val h)) q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq)
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limited st n)) s hs

end DeviceBinding.DateComparison.Six.Sharp
