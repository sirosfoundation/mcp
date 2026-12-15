-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleDevice
import DeviceBinding.FourWalletSalt

/-! # The real shared-bit device invocation at a rebuilt key

The retry bound is uniform over the registration and prior table.
No extra salt hypothesis is needed beyond the common small-fibre
assumption. The public reader uses the actual message, first point,
transfer choice and full output of that invocation. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot
open G1 G2 FourWalletRetry SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open Six (Provision request)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem prefixAux (a b : Octets) (f : Octets → Octets)
    (s : DeviceSignatureSalt) (same : a = b)
    (field : ∀ w, f w = [2,110,104] ++ (frameUint 4 w.length ++ w)) :
    bytes (a ++ f (frameUint 32 s.val)) =
    bytes (saltPrefix (bytes (b ++ f (frameUint 32 0))) ++ frameUint 32 s.val) := by
  rw [same,field,field]
  simp only [saltPrefix,frameUint_length,← List.append_assoc,octets,bytes,List.toList_toArray]
  rw [List.length_append,frameUint_length,Nat.add_sub_cancel,List.take_left]

private theorem frame_eq {f : Prop} [Decidable f] {a b : ByteArray}
    (h : (if f then some a else none) = some b) : b = a := by
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem suffix (m : MessageFields) (msg : DeviceSignatureSalt → ByteArray)
    (ok : ∀ s, frameDeviceMessage {m with nh := frameUint 32 s.val} = some (msg s))
    (s : DeviceSignatureSalt) :
    msg s = bytes (saltPrefix (msg 0) ++ frameUint 32 s.val) := by
  unfold frameDeviceMessage at ok
  have framed (u : DeviceSignatureSalt) := frame_eq (ok u)
  rw [framed s,framed 0]
  refine prefixAux _ _ _ s ?_ (fun _ => rfl)
  apply congrArg₂ (· ++ ·)
  · apply congrArg₂ (· ++ ·)
    · rfl
    · apply congrArg
      apply congrArg₂ (· ++ ·) <;> rfl
  · rfl

theorem badSalt (hash : ByteArray → BindingDigest) (small : SmallSaltFibres hash)
    (m : MessageFields) (msg : DeviceSignatureSalt → ByteArray)
    (ok : ∀ s, frameDeviceMessage {m with nh := frameUint 32 s.val} = some (msg s)) :
    (Finset.univ.filter fun s => deviceSignatureRepresentative (hash (msg s)) = 0).card ≤ 2 ^ 255 := by
  let q := saltPrefix (msg 0)
  let fibre (v : Nat) := Finset.univ.filter fun s : DeviceSignatureSalt =>
    (hash (bytes (q ++ frameUint 32 s.val))).val = v
  refine (Finset.card_le_card (t := fibre 0 ∪ fibre p256Order) ?_).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add (small q 0 (Or.inl rfl))
      (small q p256Order (Or.inr rfl))).trans (by decide)))
  intro s hs
  have h := (Finset.mem_filter.mp hs).2
  rw [suffix m msg ok s,← ZMod.val_eq_zero, deviceSignatureRepresentative_val] at h
  have width := (hash (bytes (q ++ frameUint 32 s.val))).isLt
  simp only [fibre,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold p256Order at h ⊢
  unfold q at width ⊢
  omega

variable (pk : Issuer) (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request (context pk) pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request (context pk) p.pg 128 32 p.digest n (messages d) r d
local notation "len" => count (cfg := cfg) request (context pk) pts p.pg 128 32 p.digest n

theorem retry (small : SmallSaltFibres p.digest)
    (U : Fin (C).stmt.commitments.length → TomPoint) :
    retryFailure C W U ^ (C).cap ≤ signerTail := by
  refine (cappedRetryFailure_le C W (enrolled pk p d n r).secretNonzero U).trans
    (signerTail_le ?_)
  rw [zeroRepresentativeMass,SampleableType.prEvent_uniformSample,Fintype.card_fin]
  have hs := badSalt p.digest small
    (fields {Six.request with nonce := bytes n.val} (context pk) pts (U ∘ Fin.cast (len).symm) 0)
    ((C).message U)
    (fun s => message request (context pk) pts s p.pg 128 32 p.digest n (fits pk) U)
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hs) _).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

abbrev Answer (m : ℕ) := MixedChallenge .sharedBit m cfg.reps cfg.bc

abbrev Attempt := Output BlsG1 TomPoint Key cfg (C).stmt.commitments.length
    (Answer (C).stmt.commitments.length)

variable (cache : Cache Key (Answer
  (localDevice (cfg := cfg) request (context pk) (PS.commitments p.pg id (messages d) r)
    p.pg 128 32 p.digest n).stmt.commitments.length))

noncomputable def device : ProbComp (Attempt pk p d n r) :=
  realMixed registeredDevicePointEncoding C W cache

theorem abort (small : SmallSaltFibres p.digest) :
    Pr{let z ← device pk p d n r cache}[SharedBitFSPrivacy.aborts z.view] ≤
      3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  apply le_trans (realMixed_abort_le registeredDevicePointEncoding C W cache
    (enrolled pk p d n r).limbed signerTail (fun _ => retry pk p d n r small _))
  change signerTail + (((List.ofFn (pts ∘ request.corePosition)).length * cfg.reps : ℕ) *
    transferMaskLoss cfg) ^ 32 ≤ _
  rw [List.length_ofFn]
  refine (add_le_add le_rfl transfer_le).trans_eq ?_
  unfold signerTail
  ring

theorem read {z : Attempt pk p d n r} (hz : z ∈ support (device pk p d n r cache))
    (ok : ¬ SharedBitFSPrivacy.aborts z.view) :
    ∃ U salt K tr body xs v, z.view = (U, some (salt,K,tr,body)) ∧ tr.selected = some xs ∧
      recoverView request (context pk) C len z.view = some v ∧
      Supplied (cfg := cfg) request (context pk) pts p.pg p.digest n
        (widen (cfg := cfg) len z.cache) K ((C).message U salt) v ∧
      ∀ other : Issuer, pk ≠ other →
        (installed (reps := cfg.reps) request (context other)).decodeMessage ((C).message U salt) = none := by
  obtain ⟨U,salt,K,tr,body,xs,h,hx⟩ := view_eq_of_not_aborts ok
  obtain ⟨v,hv,sup⟩ := supplied (cfg := cfg) request (context pk) pts salt p.pg 128 32 p.digest n
    (fits pk) W (enrolled pk p d n r) cache (Or.inr (Or.inr rfl)) validTransfer rfl hz h hx
  exact ⟨U,salt,K,tr,body,xs,v,h,hx,hv,sup,
    fun _ bad => cross_read pk bad _ _ _ _ (message request (context pk) pts salt
      p.pg 128 32 p.digest n (fits pk) U)⟩

end DeviceBinding.PSFour.Typed.ByIssuer
