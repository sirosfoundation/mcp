-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixBbsPath

/-! Every challenge can follow a genuine online PS signing prefix.
Keep the actual sampled issuer, the successful record and the packet.
Read the packet's DATE projection at that issuer's public context. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem inhabited_support {A : Type} (src : ProbComp A) :
    ∃ z, z ∈ support src := by
  obtain ⟨z,h,_⟩ := witness_of_bound src (fun _ => True) (by simp)
  exact ⟨z,h⟩

variable (p : Parameters) (M : Record) (i : Challenge)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  [DecidableEq (PSDate.Address GT 6 2 1)]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0})

local notation "C" => config p
local notation "X" => ByIssuer.pair C contextPs e
local notation "J" => PSDate.Config.signer C e base
local notation "V" => ByIssuer.setting C contextPs e
local notation "linked" => PSDate.Config.binds (fun j => Subtype.val (packed j))

def zeroTape : (config p).Tape := ⟨0,1,0,0,0⟩

variable (t : (config p).Tape)

def PsPath : Prop :=
  ∃ z ∈ support ((X).onlineOriginal J (live p e M t)),
    let o := z.2.2.2.1.1
    let pk := PS.publicKey p.bp₂ z.1
    (X).Accepted linked z ∧ z.2.1 = [M] ∧ z.2.2.1 = i ∧ o.issuer = pk ∧
    (pp p pk).dateView o =
      ⟨o.commitments 0,digestAt p.digest (contextPs pk) (packed i) o.commitments,packed i⟩

theorem ps_path
    (actual : Pr{let z ← (X).onlineOriginal J (live p e M t)}[
      (X).Accepted linked z ∧ z.2.1 = [M] ∧ z.2.2.2.1.1.digest =
        digestAt p.digest (contextPs (PS.publicKey p.bp₂ z.1))
          (packed z.2.2.1) z.2.2.2.1.1.commitments] = 1) :
    PsPath p M i e base t := by
  obtain ⟨⟨k,w,σ,log⟩,start⟩ := inhabited_support ((X).onlineStart J (live p e M t))
  obtain ⟨r,after⟩ := inhabited_support (game2 V σ ((live p e M t).phase2 w i))
  have hz : (k,log,i,r) ∈ support ((X).onlineOriginal J (live p e M t)) := by
    unfold Pair.onlineOriginal
    rw [mem_support_bind_iff]
    refine ⟨(k,w,σ,log),start,?_⟩
    simp only [mem_support_bind_iff,support_map]
    exact ⟨i,mem_support_uniformSample _,r,after,rfl⟩
  obtain ⟨ok,record,d⟩ := (prEvent_eq_one_iff _ _).mp actual _ hz
  obtain ⟨key,_,n⟩ := ByIssuer.key_of_accept C contextPs e (fun j => Subtype.val (packed j)) ok
  refine ⟨_,hz,ok,record,rfl,key,?_⟩
  exact congrArg₂ (DateRangePortStatement.mk (r.1.1.commitments 0)) d (Subtype.ext n)

end DeviceBinding.DateComparison.Six.Sharp
