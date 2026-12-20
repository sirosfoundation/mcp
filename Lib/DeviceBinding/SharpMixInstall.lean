-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixSix

/-! Supply the keyed reporting procedure from the public installation and scope. The hidden issuer scalar is used by the challenger only. -/
namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
variable [DecidableEq (SharpVec.Address 6 2 1)]
    {n : ℕ} {S : Type} (a : Mixed.Schedule 6 2 1 2 n BLSScalar S)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q : ℕ)
local notation "K" => Mixed.retained C H F p.cyclic u policy a packed P q
local notation "O" => Mixed.original C H F p.cyclic u policy a packed P
local notation "price" => Mixed.bound C H F p.cyclic u policy a packed P q
local notation "publicR" => Mixed.reporter C H F p.cyclic policy a packed P q

def publicHash (digest : ByteArray → BindingDigest) (scope : Octets) : Digest 6 2 1 :=
  fun params nonce _ => digestAt digest (params.domain ++ scope) nonce
noncomputable def fromPublic
    (digest : ByteArray → BindingDigest) (scope : Octets)
    (params : Config 6 2 1) (pm : PolynomialPseudonymPortConfig 2 2)
    (cyc : Function.Bijective (fun v : BLSScalar => v • params.bases.pg.Y1)) :=
  Mixed.reporter params (publicHash digest scope) pm cyc policy a packed P q

theorem public_reporter :
    fromPublic a P q p.digest (TripleProfile.scope p) C F p.cyclic = publicR := rfl
end DeviceBinding.DateComparison.Six.Sharp
