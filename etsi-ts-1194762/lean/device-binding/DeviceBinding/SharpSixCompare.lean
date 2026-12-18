-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixCalls

/-! Synchronize only the private openings and DATE tape. Compare the
three visible DATE projections precisely when their recomputed digests
and range replies agree. This is a pointwise test after release. -/

namespace DeviceBinding.DateComparison.Six.Comparison
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest Native BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option Elab.async false

variable (p : Parameters) (k : BLSScalarˣ) (pk : VectorKey)
    (i : Challenge) (w : Credential 6)
    (a : BlsG1) (c : BLSScalar) (sig : Socket.Credential.PS.Signature BlsG1)
    (t : (pp p pk).Tape) (r : Coins 6 2)
local notation "B" => bb p (nonce i)
local notation "C" => pp p pk
local notation "F" => Sharp.install p k
local notation "S" => input p (nonce i) w.value 0
local notation "W" => DatePm.Ordered.witness p (nonce i) w.value a c
local notation "V" => BbsDate.Config.Single.actual S W t.opening
local notation "U" => BbsDate.Config.Single.opened W t.opening
local notation "T" => BbsDate.Config.Single.install
  (BbsDate.Config.Single.route S (recipeBbs p.digest) V) V
local notation "Y" => PSDate.Holder.mk pk w.value sig
local notation "R" => Draw.mk r t.opening t.date (p := F)
local notation "DB" => digestAt p.digest (contextBbs (ConfiguredBbsPublicKey.point (BbsDate.Config.issuer B))) (packed i) V
local notation "DP" => digestAt p.digest (contextPs pk) (packed i) (Socket.Credential.PS.commitments p.ped DatePm.Ordered.slots w.value t.opening)
local notation "DF" => digestAt p.digest (Sharp.context (SharpVec.Config.issuer F)) (packed i) V
local notation "X" => bbsCall T U t.date
local notation "Z" => psCall C Y (packed i) DP t p.cyclic
local notation "J" => sharpCall F (packed i) (Sharp.recipe p) p.cyclic w R

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (P : PSDate.Address GT 6 2 1 → FieldWord)
    (H : Address 6 2 1 → FieldWord)
    (u : AttemptTape BLSScalar 5 2)
    (σ τ : BbsDate.Config.Single.Table)
    (o : BbsDate.Decorated (BbsDate.Packet 6 2 BLSScalar))
local notation "psOutput" => PSDate.Config.wallet C Y (packed i) DP t e p.cyclic P
local notation "keyed" => wallet F (packed i) (Sharp.recipe p) p.cyclic w R H

theorem compared
    (present : (some o,τ) ∈ support ((T).play U σ u t.date))
    (bp : DB = DP) (bf : DB = DF)
    (pReply : o.2 1 = P (.inr (Z).key))
    (fReply : o.2 1 = H (.date (J).key)) :
    bbsView B o.1 = psView C (psOutput).1 ∧
    bbsView B o.1 = sharpView F (packed i) (Sharp.recipe p) keyed ∧
    (T).dateAddress U t.date = (1,(X).key) ∧
    (C).queries Y (packed i) DP t e p.cyclic 1 = .inr (X).key ∧
    queries F (packed i) (Sharp.recipe p) p.cyclic w R 2 = .date (X).key := by
  obtain ⟨qB,b⟩ := bbs_return T U t.date σ u o τ present
  obtain ⟨qP,hP⟩ := ps_return C Y (packed i) DP t p.cyclic e P
  obtain ⟨qF,hF⟩ := sharp_return F (packed i) (Sharp.recipe p) p.cyclic w R H
  obtain ⟨eb,ep,ef⟩ := calls p k pk i w a c sig t r
  have lp : X = Z := eb.trans ((congrArg
    (atDigest p (packed i) w.value V t.opening t.date) bp).trans ep.symm)
  have lf : X = J := eb.trans ((congrArg
    (atDigest p (packed i) w.value V t.opening t.date) bf).trans ef.symm)
  refine ⟨b.trans (?_ : projection X (o.2 1) = _),b.trans ?_,qB,?_,?_⟩
  · exact (congrArg₂ projection lp pReply).trans hP.symm
  · exact (congrArg₂ projection lf fReply).trans hF.symm
  · exact qP.trans (congrArg (fun v : SharpDate.Call => Sum.inr v.key) lp.symm)
  · exact qF.trans (congrArg (fun v : SharpDate.Call => Address.date v.key) lf.symm)

end DeviceBinding.DateComparison.Six.Comparison
