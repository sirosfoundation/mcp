-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSDatePmRecovery
import DeviceBinding.DatePmMembers
import Socket.Credential.FamilyOnline

/-! Install the same credential-independent pair of native methods
in the PS experiment, without deriving a family law from the installed
presentation or appealing to a previous credential's security. -/

namespace DeviceBinding.PSDatePm.Config

open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

local notation "X" => C.pair e


theorem credentialPart : Blocks.PairCore (X) := by
  exact ⟨fun _ _ => rfl,C.family.core_sound e⟩

theorem familyPart : Blocks.MemberChecks (X) := by
  intro i o b _ h
  fin_cases i
  · exact DatePm.member C.date C.pm C.pg 0 (C.dateView o.1) (o.1.dateProof,o.2 1) b h
  · exact DatePm.member C.date C.pm C.pg 1 (C.pmView o.1) (o.1.pmProof,o.2 2) b h

theorem wiringPart : Blocks.Wiring (X) := by
  refine ⟨?_,?_⟩
  · intro o _ p
    fin_cases p
    · exact C.date.wired C.pg (C.dateView o.1) o.1.commitments rfl
    · exact C.pm.wired (C.pmView o.1) o.1.commitments rfl
  · intro M adm o _ p
    fin_cases p
    · change ([C.date.position.val].filterMap fun b =>
        ((List.ofFn C.pos)[b]?).map fun j => C.encode (M j)).length = 1
      simp [List.getElem?_ofFn,C.date.position.isLt]
    · change C.pm.meaning.iss (C.pmView o.1) (C.pm.wire.filterMap fun b =>
        ((List.ofFn C.pos)[b]?).map fun j => C.encode (M j))
      rw [← List.map_filterMap,C.projected,List.map_ofFn]
      refine ⟨List.length_ofFn,?_⟩
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact C.seedRule M adm i

variable {Nonce : Type} (encode : Nonce → Octets)
local notation "B" => (C.binds encode)
local notation "R" => C.relation e
local notation "J" => C.toConfig.signer e base
variable [DecidableEq (Address GT L N D)] [Fintype Nonce] [SampleableType Nonce]
  [Inhabited Msg] [DecidableEq Msg]
  (A : UnfAdv (Address GT L N D) FieldWord BlsG1 BlsG1 Msg Nonce
    (Family.Decorated 2 (Packet L N D k Msg)) (PS.Public BlsG2 L) L)
  (q₁ q₂ : ℕ)

theorem qualifiedRecovery (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (X).onlineRetained J A q₂ =ᵈ (X).onlineOriginal J A) ∧
    Pr{let z ← (X).onlineRetained J A q₂}[(X).Accepted B z.1.1 ∧ ¬ C.Recovered e encode z.1] ≤
      (3 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A q₂ ∧
    expRuns ((X).onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have law := Blocks.online (X) J A q₂ s hs R (C.implements e)
    (C.shape e) B (fun _ => 1) (C.oneNonce encode inj)
    (C.mult e) (ℓ := BbsDate.ell) (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩)
    (C.credentialPart e) (C.familyPart e) (C.wiringPart e) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,?_⟩
  · refine (prEvent_mono _ _ _ (fun z h =>
      ⟨h.1,fun ok => h.2 (C.decoded e encode h.1 ok)⟩)).trans (law.2.1.trans (le_of_eq ?_))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num [mul_comm (q₁ : ℝ≥0∞)]
  · exact law.2.2.trans (le_of_eq (by push_cast; ring))

end DeviceBinding.PSDatePm.Config
