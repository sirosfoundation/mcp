-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedMessage
import DeviceBinding.FourWalletAdmission

/-! # The same PS signed limbs and blinders admit the native device wallet -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

open SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy
variable {cfg : TransferConfig} (pg : PedGens BlsG1) (cap sets : ℕ)
    (hash : ByteArray → BindingDigest) (n : PluginNonce)

open Socket.Credential
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable (m r : Fin N → BLSScalar) (d : {s : P256Scalar // s ≠ 0})
local notation "D" => PS.commitments pg id m r
local notation "C" => localDevice (cfg := cfg) req context D pg cap sets hash n
local notation "len" => count (cfg := cfg) req context D pg cap sets hash n

def deviceWitness : Witness C where
  m i := (m (req.corePosition (Fin.cast len i))).val
  s i := r (req.corePosition (Fin.cast len i))
  d := d.val

private theorem list_cast {a b : ℕ} (h : a = b) (f : Fin b → ℕ) :
    List.ofFn (fun i => f (Fin.cast h i)) = List.ofFn f := by
  subst a
  rfl

theorem admissible (cyclic : Function.Bijective (fun z : BLSScalar => z • pg.Y1))
    (enrolled : DeviceEnrollment cfg.bx (d.val • p256Generator))
    (signed : List.ofFn (fun j => (m (req.corePosition j)).val) = enrolled.issuedLimbs) :
    Admitted C (deviceWitness req context pg cap sets hash n m r d) := by
  obtain ⟨f,hf⟩ := cyclic.surjective pg.Y0
  refine admitted_of_enrollment _ _ d.property enrolled ?_ ?_ ⟨f,hf.symm⟩ (G1.tomHT_span _)
  · exact (list_cast len (fun j => (m (req.corePosition j)).val)).trans signed
  · intro j
    have read : (C).stmt.commitments.get j =
        (D) (req.corePosition (Fin.cast len j)) := List.get_ofFn _ _
    rw [read]
    change m _ • pg.Y0 + r _ • pg.Y1 =
      ((m (req.corePosition (Fin.cast len j))).val : BLSScalar) • pg.Y0 +
        r (req.corePosition (Fin.cast len j)) • pg.Y1
    rw [ZMod.natCast_zmod_val,id_eq]

end DeviceBinding.PSFour.Typed
