-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicScalarPartners
import DeviceBinding.G9WireOutput
import DeviceBinding.SelectedOriginalAuthentication
import RegisteredSchemaRouter

/-! # Retaining the registered wire under a scalar first-block replay

The proof concerns the original bytes with a new table. It makes no
claim that a replaying prover chooses these bytes or still verifies.
-/
namespace DeviceBinding.SharedShaReplay.FourEntry

open AcceptedTranscript AcceptedTranscript.G9 CanonicalFourSlot Socket SharedShaXmd

set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option exponentiation.threshold 1024
variable {limbs coreCount L k : Nat} {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}
variable {H : PublicSHA} (o : RegisteredWireOutput base date pm H)

def retainedKey : LogicalDeviceKey :=
  (deviceCodec base).hashIn ((runtimeDevicePort base (fun r : RegisteredWireOutput base date pm H => r.original)).statement o)
    ((runtimeDevicePort base (fun r : RegisteredWireOutput base date pm H => r.original)).first o)

private theorem retainedMessage_long : 108 < (retainedKey o).1.size := by
  obtain ⟨_, _, statement, hn, msg, width, holder⟩ :=
    registeredBbsEph_signingFrame o.originalRead rfl
  change (retainedKey o).1 = deviceMessageAddress statement o.request.nonce hn at msg
  rw [msg, deviceMessageAddress_size]
  omega

/-- All device inputs here are the original request's. The frame reader
supplies the size bound for the actual signing message. -/
theorem registeredReplay_device (G : PublicShake) (i : Fin 3) (text : ByteArray)
    (w : BindingDigest) (p : Profile) (fit : base.transfer.bc ≤ 384) :
    let new := changeFirst H i text w
    let key := retainedKey o
    new key.1 = H key.1 ∧ fixedRoot new key = fixedRoot H key ∧
    fixedDeviceAnswer new G p limbs base.transfer.reps base.transfer.bc fit key =
      fixedDeviceAnswer H G p limbs base.transfer.reps base.transfer.bc fit key :=
  scalarReplay_device H G i text w p limbs base.transfer.reps base.transfer.bc fit _
    (retainedMessage_long o)

theorem registeredReplay_envelope (i : Fin 3) (text : ByteArray) (w : BindingDigest) :
    changeFirst H i text w (bytes o.output.envelope) = H (bytes o.output.envelope) := by
  refine Function.update_of_ne ?_ ..
  intro eq
  have sizes := congrArg ByteArray.size eq
  rw [bytes_size_octets, o.canonicalEnvelope, frameEnvelope_single_length, cell,
    AuxiliaryXmd.firstAddress, blockKey_size] at sizes
  have lw : 34 + (mixedScalarDST i).size ≤ 108 := by fin_cases i <;> decide
  omega

private theorem read_plugins_eq (left right : PublicSHA)
    {r : BbsEphRequest limbs coreCount L} (b : BbsEphOutput r)
    (env : left (bytes b.envelope) = right (bytes b.envelope)) :
    readOriginalScalarPlugins date pm left b = readOriginalScalarPlugins date pm right b := by
  unfold readOriginalScalarPlugins
  simp only [env]

/-- Re-decoding the same presentation under the new public SHA table
preserves the BBS/EPH output, raw disclosures, signed positions and both
scalar plugin statements and proofs. This is a reader equality only. -/
theorem registeredReplay_read (i : Fin 3) (text : ByteArray) (w : BindingDigest)
    (tail : base.scope.issuerSchema.getLast? = some 0) :
    let new := changeFirst H i text w
    ∃ r : RegisteredWireOutput base date pm new,
      readRegisteredWireOutput base date pm new o.request o.output.envelope o.output.presentation = some r ∧
      r.request = o.request ∧ r.original = o.original ∧ r.scalarResult = o.scalarResult ∧
      retainedKey r = retainedKey o := by
  intro new
  have reg : NamesSchema o.request base.scope.issuerSchema new := by
    have same := scalarReplay_schema H i text _ w (registeredSchemaAddress_tail _ tail)
    unfold NamesSchema schemaReplyBytes
    rw [show new _ = H _ from same]
    exact o.schema
  have plugin : readOriginalScalarPlugins date pm new o.output = some o.scalarResult :=
    (read_plugins_eq new H o.output (registeredReplay_envelope o i text w)).trans o.scalarRead
  let r : RegisteredWireOutput base date pm new :=
    ⟨o.request, o.oneCredential, o.threePlugins, reg, o.registration, o.pluginBinding,
      o.output, o.canonicalEnvelope, o.scalarResult, plugin⟩
  exact ⟨r, r.read, rfl, rfl, rfl, rfl⟩

end DeviceBinding.SharedShaReplay.FourEntry
