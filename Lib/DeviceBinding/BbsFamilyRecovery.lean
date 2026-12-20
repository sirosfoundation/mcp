-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmRecovery
import DeviceBinding.DatePmMembers
import Socket.Credential.FamilyOnline
import Socket.Credential.BbsFamilyCore

/-! Install the same credential-independent pair of native methods
in the Bbs experiment, without deriving a family law from the installed
presentation or appealing to a previous credential's security. -/

namespace DeviceBinding.BbsDatePm.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {L N k : ℕ} {Msg : Type} (C : Config L N k Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N k Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check

local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugins pair)
local notation "Disc" => (fun z : Decorated Output => BbsDate.Packet.disclosed (Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc


theorem credentialPart : Blocks.PairCore (Y) := by
  refine Bbs.coreOnly X C.encode C.admits Disc (coreSound _ _ _ _ _) ?_ ?_
  · intro z hz
    exact ((C.toConfig.check_iff _).mp hz).2.1
  · intro z hz
    exact ((C.toConfig.check_iff _).mp hz).1

theorem familyPart : Blocks.MemberChecks (Y) := by
  intro i o b _ h
  fin_cases i
  · exact DatePm.member C.date C.pm C.pg 0 (C.dateView o.1) (o.1.dateProof,o.2 1) b h
  · exact DatePm.member C.date C.pm C.pg 1 (C.pmView o.1) (o.1.pmProof,o.2 2) b h

theorem wiringPart : Blocks.Wiring (Y) := by
  refine ⟨?_,fun M a o _ j => C.linked pair sample key sign nd M o j a⟩
  · intro z _ i
    let o := z.1
    fin_cases i
    · exact C.date.wired C.pg (C.dateView o) o.statement.fields.commitments rfl
    · exact C.pm.wired (C.pmView o) o.statement.fields.commitments rfl

variable {Nonce : Type} [Fintype Nonce] [SampleableType Nonce] [Inhabited Msg] [DecidableEq Msg]
  (encode : Nonce → Octets)
  (A : UnfAdv Addresses FieldWord BLSScalar BlsG1 Msg Nonce (Decorated (Packet L N k Msg))
    (ConfiguredBbsPublicKey C.setup) L) (q₁ q₂ : ℕ)

local notation "R" => C.relation pair sample key sign nd
local notation "Binds" => C.binds pair encode
local notation "J" => BbsDraw.signer X

/-- The nonce is supplied independently of the pre-nonce signing prefix.
The failure event requires the witness assembled from the real outputs,
even when some other satisfying record exists. -/
theorem qualifiedRecovery (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (Y).onlineRetained J A q₂ =ᵈ (Y).onlineOriginal J A) ∧
    Pr{let z ← (Y).onlineRetained J A q₂}[(Y).Accepted Binds z.1.1 ∧ ¬ C.Recovered pair sample key sign nd encode z.1] ≤
      (3 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 3) * ell : ℝ≥0∞) / Fintype.card FieldWord + (Y).onlineScans J A q₂ ∧
    expRuns ((Y).onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have law := Blocks.online (Y) J A q₂ s hs R (C.implements pair sample key sign nd)
    (C.shape pair sample key sign nd) Binds (fun _ => 1) (C.oneNonce pair encode inj)
    (mult V C.check) (ℓ := ell) (fun _ => ⟨slot_bound,le_rfl⟩)
    (C.credentialPart pair sample key sign nd) (C.familyPart pair sample key sign nd) (C.wiringPart pair sample key sign nd) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,?_⟩
  · refine (prEvent_mono _ _ _ (fun z h =>
      ⟨h.1,fun v => h.2 (C.decoded pair sample key sign nd encode h.1 v)⟩)).trans
      (law.2.1.trans (le_of_eq ?_))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  · exact law.2.2.trans (le_of_eq (by push_cast; ring))

end DeviceBinding.BbsDatePm.Config
