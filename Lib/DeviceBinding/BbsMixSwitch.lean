-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixComparison

/-! The extra call is made once, before the variable-length client. Its returned row remains in the genuine provider game. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)
variable (nd : ∀ y, e y p.bp₂ = 0 → y = 0) (A : Adv p)
    {n : ℕ} (a : Schedule (good p) n A.St) (q₂ : ℕ)
local notation "C" => registered p
local notation "keys" => (pure (Parameters.signingKey p (DateComparison.Six.nonce 0)) : ProbComp (ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))))
local notation "dummy" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) (_ : Record) =>
    (none : Option (BlsG1 × BLSScalar)))
local notation "V" => BbsDatePm.Config.ports C e
local notation "Stg" => BbsDatePm.setting V (BbsDatePm.Config.check C)
local notation "core" => BbsDatePm.Config.bbs C e keys id dummy nd
local notation "X" => BbsDatePm.socket V (BbsDatePm.Config.check C) (BbsDate.Config.pg (BbsDatePm.Config.toConfig C)) core (BbsDatePm.Config.plugins C e)
local notation "Disc" => (fun z : Submitted => BbsDate.Packet.disclosed (BbsDatePm.Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X (BbsDate.Config.encode (BbsDatePm.Config.toConfig C)) (BbsDate.Config.admits (BbsDatePm.Config.toConfig C)) Disc
local notation "J" => BbsDraw.signer X
local notation "K" => p.signingKey (DateComparison.Six.nonce 0)
local notation "Prog" => proceed e C A (good p) a (front p) q₂
local notation "R" => BbsDatePm.Config.relation C e keys id dummy nd
local notation "Binds" => BbsDatePm.Config.binds C e encode
local notation "E" => execute e p a
local notation "Finish" => finish e C A (good p) q₂
local notation "Reporter" => reporter e C A (good p) a (front p) q₂
local notation "request" => auxiliary p.gen p.domain

noncomputable def risk :=
  Pr{let z ← Pair.onlineTrial J Reporter}[Report.event (Y) z.1 z.2.2 z.2.1]
noncomputable def charge := fee e p A a + 2 / (blsOrder : ℝ≥0∞) + (blsOrder : ℝ≥0∞)⁻¹

theorem transfer :
    Pr{let w ← scored e p A a q₂}[Report.event (Y) K w.2 w.1] ≤
      risk e p nd A a q₂ + charge e p A a := by
  have law : Pair.onlineTrial J Reporter =
      (fun z => (K,z)) <$> (simulateQ ((J).online K) (Tree.extra request Prog)).run [] := by
    unfold Pair.onlineTrial
    change (keys >>= _) = _
    erw [pure_bind]
    rfl
  erw [risk,law,Tree.extra_law request Prog J K (suffix e C A (good p) a (front p) q₂ J K)]
  refine Supplement.Variable.independent (Y) J request K (scored e p A a q₂)
    (Tree.answer Prog J K) (fee e p A a) (2 / blsOrder) ((blsOrder : ℝ≥0∞)⁻¹) ?_ (fun _ hm => (supplied p hm).2.2.le) (atom _ _)
  intro m hm d _ ok
  change checkedBbsSign p.gen p.domain p.x d m ≠ none at ok
  obtain ⟨⟨v,b⟩,hr⟩ := Option.ne_none_iff_exists'.mp ok
  have good : SigEq p.gen p.domain p.x m v b := by
    classical
    have accept := hr
    unfold AnonymousEnrollment.checkedBbsSign at accept
    dsimp only at accept
    split at accept
    · contradiction
    next h =>
      cases accept
      exact (AnonymousEnrollment.checkedBbsSign_success p.gen p.domain p.x d m p.x_ne
        (fun eq => h (.inr (.inl eq))) (fun eq => h (.inr (.inr (.inl eq))))
        (supplied p hm).2.1).2
  obtain ⟨aux,save,valid⟩ := sample_of_success _ _ _ _ _ _ good
  exact comparison e p nd A a q₂ m _ aux (by
    change fromReply p.gen p.domain m (checkedBbsSign p.gen p.domain p.x d m) = _
    rw [hr,save]) valid

end DeviceBinding.BbsShows.Mixed
