-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.OnlineGame

/-! # The same five reduction families under the live random signer
Both signing clients have a public interface. The local experiments
sample an independent fresh run of setup and issuance, as before. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


noncomputable def onlineForge
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L)
      (Option ((Fin L → F) × I.Auth))) : ℝ≥0∞ :=
  Pr{let z ← onlineTrial J attack}[IsForgery I z.1 z.2.1 z.2.2]

noncomputable def onlineFail
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L)
      (Option I.Failure)) : ℝ≥0∞ :=
  Pr{let z ← onlineTrial J attack}[IsFailure I z.1 z.2.1]

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

  [DecidableEq F] [DecidableEq G] [DecidableEq Msg]

noncomputable def onlineScans : ℝ≥0∞ :=
  onlineForge J (X.forger A q₂) + onlineFail J (X.reporter A q₂) +
    pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> X.onlineRecovery J A q₂) +
    encAdv X.frame.enc ((fun z => X.scanEncoding z.1.2.1 z.1.2.2.2) <$> X.onlineRecovery J A q₂) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.onlineRecovery J A q₂)

variable (limit : ℕ)

noncomputable def onlineLimitedScans : ℝ≥0∞ :=
  onlineForge J (X.limitedMap A q₂ limit X.authOut) +
    onlineFail J (X.limitedMap A q₂ limit X.failOut) +
    pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> X.onlineLimited J A q₂ limit) +
    encAdv X.frame.enc ((fun z => X.scanEncoding z.1.2.1 z.1.2.2.2) <$>
      X.onlineLimited J A q₂ limit) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.onlineLimited J A q₂ limit)

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
local notation "Tape" => J.install s

include hs
theorem onlineScans_eq :
    X.machineScans Tape A q₂ = X.onlineScans J A q₂ := by
  have auth := onlineTrial_law J s (X.forger A q₂) fun pk => (X.issuer_calls A q₂ s hs pk).1
  have fail := onlineTrial_law J s (X.reporter A q₂) fun pk => (X.issuer_calls A q₂ s hs pk).2
  have same := X.onlineRecovery_law J A q₂ s hs
  simp only [machineScans,onlineScans,machineForge,machineFail,onlineForge,onlineFail,pedAdv,
    encAdv,plugAdv,prEvent_map,auth.prEvent_eq,fail.prEvent_eq,same.prEvent_eq]

theorem onlineLimitedScans_eq :
    X.machineLimitedScans Tape A q₂ limit = X.onlineLimitedScans J A q₂ limit := by
  have auth := onlineTrial_law J s (X.limitedMap A q₂ limit X.authOut)
    fun pk => X.limitedMap_calls A q₂ limit X.authOut pk s (hs pk)
  have fail := onlineTrial_law J s (X.limitedMap A q₂ limit X.failOut)
    fun pk => X.limitedMap_calls A q₂ limit X.failOut pk s (hs pk)
  have same := X.onlineLimited_law J A q₂ s hs limit
  simp only [machineLimitedScans,onlineLimitedScans,machineForge,machineFail,onlineForge,onlineFail,
    pedAdv,encAdv,plugAdv,prEvent_map,auth.prEvent_eq,fail.prEvent_eq,same.prEvent_eq]

end Socket.Credential.Pair
