-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmComparison
import Socket.Credential.WordReader

/-! # The common verifier client on both concrete layouts

Collect the exact two plugin challenges of the original packet. Given
common plugin inputs and recorded plugin words, the output includes
the two replies, decisions and complete two-tag portion of the final
table. No claim is made about equality of the credential-core verdict. -/

namespace DeviceBinding.DatePm
open AcceptedTranscript Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg : Type} (b : BbsDatePm.Config L N k Msg)
  (p : PSDatePm.Config L N D k Msg)
  (x : BbsDatePm.Packet L N k Msg) (y : PSDatePm.Packet L N D k Msg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (a c : Fin 3 → FieldWord)
local notation "B" => BbsDatePm.setting (b.ports e) b.check
local notation "P" => p.setting e

open Socket.Credential OracleImage OracleComp OracleSpec
abbrev Observations := (Fin 2 → FieldWord) × (Fin 2 → Bool)

def payload {A : Type} : Address A → Payload :=
  Sum.elim (fun _ => (0,ByteArray.empty)) id

def inspect (keys : Fin 2 → Payload) (check : Fin 2 → FieldWord → Bool) :
    Client Payload Observations := do
  let answers ← WordReader.collect keys
  return (answers,fun i => check i (answers i))

noncomputable def bbsClient : Client Payload Observations :=
  inspect (fun i => payload ((B).hashOf i.succ (x,a)))
    (fun i => ((B).fs i.succ).accepts ((B).stmt i.succ (x,a)) ((B).proof i.succ (x,a)))

noncomputable def psClient : Client Payload Observations :=
  inspect (fun i => payload ((P).hashOf i.succ (y,c)))
    (fun i => ((P).fs i.succ).accepts ((P).stmt i.succ (y,c)) ((P).proof i.succ (y,c)))

theorem same_program (cfg : SameConfig b p) (h : SameFields x y)
    (same : ∀ i : Fin 2, a i.succ = c i.succ) :
    bbsClient b x e a = psClient p y e c := by
  unfold bbsClient psClient
  congr 1
  · funext i
    obtain ⟨v,hb,hp⟩ := challenge b p x y e a c cfg h i
    rw [hb,hp]
    rfl
  · funext i reply
    exact verifier b p x y e a c cfg h i (same i) reply

local notation "PSKey" => PSDate.Core L N D × PSDate.First GT N D
theorem actual [DecidableEq (PSDate.Core L N D × PSDate.First GT N D)]
    {α β : Type} (cfg : SameConfig b p) (h : SameFields x y)
    (same : ∀ i : Fin 2, a i.succ = c i.succ)
    (σ : Cache BbsDatePm.Addresses FieldWord) (τ : Cache (PSDatePm.Address GT L N D) FieldWord)
    (hc : Consistent σ τ) (U : Client ByteArray α) (W : Client PSKey β) :
    (fun z => (z.1.2,project (partition ByteArray).right z.2)) <$>
      (simulateQ roImpl ((partition ByteArray).play U (bbsClient b x e a))).run σ =ᵈ
    (fun z => (z.1.2,project (partition PSKey).right z.2)) <$>
      (simulateQ roImpl ((partition PSKey).play W (psClient p y e c))).run τ := by
  rw [same_program b p x y e a c cfg h same]
  exact after_core σ τ hc U W _

end DeviceBinding.DatePm
