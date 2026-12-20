-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LinkSMPrivacy
import DeviceBinding.OnCurvePrivacy
import DeviceBinding.TransferPrivacy

/-! # The exact parsed verifier on the local shared-bit simulators -/

namespace DeviceBinding

open OracleComp

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

/-- Assemble the exact parsed verification input from the local transcript checks. -/
theorem sharedBitBody_verifies {cfg : TransferConfig}
    (messageHash : ByteArray → P256Scalar) (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (words : ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc)
    (T : Fin stmt.commitments.length → Tom) (K : P256Point)
    (Kentry : Fin stmt.commitments.length → Fin cfg.reps → G1 × Tom)
    (rEntry : Fin stmt.commitments.length → Fin cfg.reps → TransferPayload)
    (oc : OnCurve.LocalTranscript Tom) (linkSM : LinkSMPrivacy.Transcript Tom)
    (hBits : cfg.bx = stmt.limbBits) (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    (hK : K ≠ 0) (hHash : messageHash stmt.message ≠ 0) (hX : p256XModOrder K ≠ 0)
    (hTransfer : ∀ j i, TransferVerify cfg Y0 Y1 GT HT
      ⟨stmt.commitments.get j, T j, (Kentry j i).1, (Kentry j i).2⟩
      ((rEntry j i).response (words.transfer j i).val))
    (hOC : OnCurve.Verify GT HT (foldTom cfg.bx (List.ofFn T)).1 (foldTom cfg.bx (List.ofFn T)).2
      p256B oc.1 (fieldChallenge words.onCurve : TomScalar) oc.2)
    (hLink : PAVerify GT HT (linkCommitments (foldTom cfg.bx (List.ofFn T))
      (tomCommitPoint GT HT (p256Coordinates (deviceH p256_order_annihilates (messageHash stmt.message) K)) (0, 0))
      linkSM.C_W) linkSM.link.1 (fieldChallenge words.link : TomScalar) linkSM.link.2)
    (hrs : List.Forall₂ (LinkSMPrivacy.RoundChecks GT HT K linkSM.C_W)
      (List.ofFn words.smBit) linkSM.rounds) :
    ∃ (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
      (reply : DeviceResponses stmt.commitments.length cfg.reps),
      first.noncePoint = K ∧ first.tom = T ∧ first.linkedPoint = linkSM.C_W ∧
      first.onCurve = oc.1 ∧ reply.onCurve = oc.2 ∧ first.link = linkSM.link.1 ∧ reply.link = linkSM.link.2 ∧
      List.ofFn (fun i : SMRound => (first.sm i, reply.sm i)) = linkSM.rounds ∧
      (∀ j i, (first.transferG1 j i, first.transferTom j i) = Kentry j i ∧ reply.transfer j i = rEntry j i) ∧
      ParsedDeviceVerify p256_order_annihilates messageHash Y0 Y1 GT HT cfg stmt first words reply := by
  have hbitsLen : (List.ofFn words.smBit).length = 128 := List.length_ofFn
  have hlen : linkSM.rounds.length = 128 := hrs.length_eq.symm.trans hbitsLen
  let rs (i : SMRound) : SMPrivacy.Transcript Tom := linkSM.rounds.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
  let first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps :=
    ⟨K, T, fun j i => (Kentry j i).1, fun j i => (Kentry j i).2, oc.1, linkSM.C_W, linkSM.link.1,
      fun i => (rs i).1⟩
  let reply : DeviceResponses stmt.commitments.length cfg.reps := ⟨rEntry, oc.2, linkSM.link.2, fun i => (rs i).2⟩
  refine ⟨first, reply, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  · apply List.ext_get (List.length_ofFn.trans hlen.symm)
    intro n hn hm
    rw [List.get_ofFn]
    rfl
  refine ⟨hBits, hAllowed, hCfg, hCount, hK, hHash, hX, hLink, hTransfer, hOC, ?_⟩
  · intro i
    let b := words.smBit i
    have hi : i.val < (List.ofFn words.smBit).length := by rw [hbitsLen]; exact i.isLt
    have hb : (List.ofFn words.smBit).get ⟨i.val, hi⟩ = b := List.get_ofFn _ _
    have he := hrs.get (i := i.val) hi (show i.val < linkSM.rounds.length by rw [hlen]; exact i.isLt)
    change SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K linkSM.C_W (rs i).1
      ((List.ofFn words.smBit).get ⟨i.val, _⟩).toNat
      (((List.ofFn words.smBit).get ⟨i.val, _⟩).toNat : TomScalar) (rs i).2 at he
    rw [hb] at he
    have hpa : b.toNat = paChallenge words i := by
      cases hbit : words.smBit i <;> simp [b, paChallenge, hbit]
    change SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K linkSM.C_W (rs i).1 b.toNat
      (paChallenge words i : TomScalar) (rs i).2
    rw [← hpa]
    exact he

/-- The locally simulated transfer entries, on-curve transcript and joint link
and SM body assemble into a proof accepted by the exact parsed mode-1 verifier.
The statement includes configuration checks and the public signature-stage
checks. The challenge words are fixed and supplied to all subproofs. -/
theorem sharedBitSimulatedBody_verifies {cfg : TransferConfig}
    (messageHash : ByteArray → P256Scalar) (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (words : ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc)
    (T : Fin stmt.commitments.length → Tom) (K : P256Point)
    (Kentry : Fin stmt.commitments.length → Fin cfg.reps → G1 × Tom)
    (rEntry : Fin stmt.commitments.length → Fin cfg.reps → TransferPayload)
    (oc : OnCurve.LocalTranscript Tom) (linkSM : LinkSMPrivacy.Transcript Tom)
    (hBits : cfg.bx = stmt.limbBits) (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    (hK : K ≠ 0) (hGT : GT ≠ 0) (hHash : messageHash stmt.message ≠ 0) (hX : p256XModOrder K ≠ 0)
    (hTransfer : ∀ j i, (Kentry j i, some (rEntry j i)) ∈
      support (transferObservedSim cfg Y0 Y1 GT HT (stmt.commitments.get j) (T j) (words.transfer j i).val))
    (hOC : oc ∈ support (OnCurve.localSim GT HT (foldTom cfg.bx (List.ofFn T)).1
      (foldTom cfg.bx (List.ofFn T)).2 p256B (fieldChallenge words.onCurve : TomScalar)))
    (hLinkSM : linkSM ∈ support (LinkSMPrivacy.sim GT HT (foldTom cfg.bx (List.ofFn T))
      K (messageHash stmt.message) words)) :
    ∃ (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
      (reply : DeviceResponses stmt.commitments.length cfg.reps),
      first.noncePoint = K ∧ first.tom = T ∧ first.linkedPoint = linkSM.C_W ∧
      first.onCurve = oc.1 ∧ reply.onCurve = oc.2 ∧ first.link = linkSM.link.1 ∧ reply.link = linkSM.link.2 ∧
      List.ofFn (fun i : SMRound => (first.sm i, reply.sm i)) = linkSM.rounds ∧
      (∀ j i, (first.transferG1 j i, first.transferTom j i) = Kentry j i ∧ reply.transfer j i = rEntry j i) ∧
      ParsedDeviceVerify p256_order_annihilates messageHash Y0 Y1 GT HT cfg stmt first words reply := by
  obtain ⟨hl, hrs⟩ := LinkSMPrivacy.sim_verify words hK hGT hLinkSM
  exact sharedBitBody_verifies messageHash Y0 Y1 GT HT stmt words T K Kentry rEntry oc linkSM
    hBits hAllowed hCfg hCount hK hHash hX
    (fun j i => transferObservedSim_verify (words.transfer j i).isLt (hTransfer j i))
    (OnCurve.localSim_verify hOC) hl hrs

end DeviceBinding
