-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergePublic
import DeviceBinding.SharpMergeSchedule

/-! The service uses a single public simulation per requested show. The public denial bit is drawn once, regardless of the number of rounds. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Exposure (Steps Tbl)
open SignatureRetry
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]
    {S : Type} (a : Steps L N D k S) (notify : S → Bool → S)
    (seen : Fin D → BLSScalar) (name : BlsG1)

noncomputable def resume (s : S) (t : Tbl L N D) :=
  Socket.Credential.Exposure.publicRun
    (Socket.Credential.Exposure.serve (fun i u => simulate p i hash pm cyclic u seen name))
    a notify s t ((fun d => decide (d = 0)) <$> ($ᵗ BLSScalar))

variable {Raw Nonce : Type} [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw S)
    (encode : Nonce → PluginNonce)
    (P : Config L N D → S → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k))
    (q : ℕ)

noncomputable def send :=
  Exposure.reporter hash pm client (resume p hash pm cyclic a notify seen name) encode P q p

theorem callBudget (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    IsQueryBoundP (send p hash pm cyclic a notify seen name client encode P q)
      (fun u => u.isRight = true) s :=
  Exposure.calls p hash pm client _ encode P q s hs

end DeviceBinding.SharpVec.WithPm.OnePass
