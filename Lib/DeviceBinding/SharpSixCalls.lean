-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSharedCall
import DeviceBinding.SharpSixProfile

/-! Compare the real range calls on one layout. Draw the same openings
and DATE tape for the pointwise test. Each header uses its own key
and the two commitments. Agreement of the digests is neither a
registration condition nor needed for the native range checks. -/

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
local notation "PC" => PSDate.Config.coreStatement C Y (packed i) 0 t
local notation "DB" => digestAt p.digest (contextBbs (ConfiguredBbsPublicKey.point (BbsDate.Config.issuer B))) (packed i) V
local notation "DP" => digestAt p.digest (contextPs pk) (packed i) (Socket.Credential.PS.commitments p.ped DatePm.Ordered.slots w.value t.opening)
local notation "DF" => digestAt p.digest (Sharp.context (SharpVec.Config.issuer F)) (packed i) V
local notation "X" => bbsCall T U t.date
local notation "Z" => psCall C Y (packed i) DP t p.cyclic
local notation "J" => sharpCall F (packed i) (Sharp.recipe p) p.cyclic w R

def atDigest (p : Parameters) (n : PluginNonce) (m : Record) (v : Points)
    (rho : Fin 2 → BLSScalar) (tape : SharpDate.Tape DatePm.Example.datePort)
    (d : BindingDigest) : SharpDate.Call :=
  ⟨Reuse.localDate DatePm.Example.datePort,p.ped,⟨v 0,d,n⟩,p.cyclic,(m 1,rho 0),tape⟩

local notation "common" => atDigest p (packed i) w.value V t.opening t.date

theorem points :
    V = (PC).commitments ∧
    V = (prepared F (packed i) (Sharp.recipe p) w R).points.commitments := by
  constructor <;> funext j <;> fin_cases j <;> rfl

theorem calls :
    X = common DB ∧ Z = common DP ∧ J = common DF := by
  obtain ⟨ep,ef⟩ := points p k pk i w a c sig t r
  refine ⟨rfl,?_,?_⟩
  · rw [ep]
    rfl
  · rw [ef]
    rfl

theorem checks (hi : (w.value 1).val ≤ 40176)
    (d : BindingDigest) (reply : FieldWord) :
    (projection (common d) reply).check reply = true := by
  exact SharpDate.date_accepts (common d).d p.ped (common d).statement p.cyclic
    (common d).opening t.date (fun _ => reply) rfl (Nat.zero_le _) hi

theorem native_checks (hi : (w.value 1).val ≤ 40176) (x y z : FieldWord) :
    (projection X x).check x = true ∧ (projection Z y).check y = true ∧
      (projection J z).check z = true := by
  obtain ⟨eb,ep,ef⟩ := calls p k pk i w a c sig t r
  rw [eb,ep,ef]
  exact ⟨checks p pk i w a c t hi _ _,
    checks p pk i w a c t hi _ _,
    checks p pk i w a c t hi _ _⟩

end DeviceBinding.DateComparison.Six.Comparison
