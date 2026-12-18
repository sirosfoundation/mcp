-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPrior
import DeviceBinding.FourWalletRecovery

/-! A typed 256-bit nonce for the BBS# trial. Only the integer codec
is shared with the separate four-slot development. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

abbrev Nonce32 := Fin (2^256)

def nonce32 (n : Nonce32) : PluginNonce :=
  ⟨frameUint 32 n.val, by rw [frameUint_length]; decide⟩

theorem nonce_length (n : Nonce32) : (nonce32 n).val.length = 32 :=
  frameUint_length _ _

theorem nonce_bytes (n : Nonce32) :
    bytes (nonce32 n).val = FourWallet.recoveryNonce n := rfl

theorem nonce_unsigned (n : Nonce32) : unsigned (nonce32 n).val = n.val :=
  unsigned_frameUint 32 n.val n.isLt

theorem nonce_inj : Function.Injective nonce32 := by
  intro i j h
  apply Fin.ext
  rw [← nonce_unsigned i, h, nonce_unsigned]

theorem nonce_onto (n : PluginNonce) (h : n.val.length = 32) :
    ∃! i, nonce32 i = n := by
  have hB : (bytes n.val).size = 32 := by simp [bytes,ByteArray.size,h]
  obtain ⟨i,hi⟩ := FourWallet.recoveryNonce_covers ⟨bytes n.val,hB⟩
  have same : nonce32 i = n := by
    apply Subtype.ext
    have ee : bytes (nonce32 i).val = bytes n.val := hi
    simpa [bytes,octets] using congrArg octets ee
  exact ⟨i,same,fun j hj => nonce_inj (hj.trans same.symm)⟩

variable (p : Parameters) (d : Request) (hash : Digest)

theorem prior_fee32 (σ : Table) (q₁ : ℕ) (size : CacheSize σ q₁) :
    Pr{let n ← $ᵗ Nonce32}[Occupied p d hash σ (nonce32 n)] ≤
      (q₁ : ℝ≥0∞) / 2^256 := by
  simpa only [Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    prior_fee p d hash σ nonce32 nonce_inj q₁ size

/-- This is the chance of occupied nonce scope. It need not be the
probability of an actual hit on the submitted packet. -/
theorem one_occupied [DecidableEq Address] (m : Nonce32) (o : Packet)
    (i : Fin 3) (word : FieldWord) :
    let prior : Table := fun a => if a = key p d (nonce32 m) hash o i then some word else none
    Pr{let n ← $ᵗ Nonce32}[Occupied p d hash prior (nonce32 n)] = (1 : ℝ≥0∞) / 2^256 := by
  intro prior
  have exactEvent : (fun n => Occupied p d hash prior (nonce32 n)) = (fun n => n = m) := by
    funext n
    apply propext
    constructor
    · rintro ⟨u,j,h⟩
      simp only [prior] at h
      split at h
      · exact nonce_inj (one_nonce p d hash _ _ u o j i ‹_›)
      · cases h
    · rintro rfl
      exact ⟨o,i,by simp [prior]⟩
  rw [exactEvent,SampleableType.prEvent_uniformSample_eq_singleton]
  simp only [Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,one_div]

end DeviceBinding.SharpDate.Replay
