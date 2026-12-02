-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourSocket

/-! # Joint extraction for the mixed canonical device application

The layout is the BBS core followed by date-range, pseudonym and device-binding.
The device checks, compatibility relation, extractor, logical key and EV-3
positions are fixed by the canonical adapter. The published loss concerns
native ideal interface answers. Concrete SHA-256/SHAKE/XMD replacement and
inner digest/prequery events are separate bridge terms.

For a concrete registry instance, the scalar ports must interpret the actual
CD-7, RP-7 and PM-7 parsed statements, points, first messages, response scalars
and hash preimages. Their soundness fields carry CD-10 and the two native
plugin extractors through that representation. The registration check below
validates the device mode and profile bytes and the checked schema width;
`coreDecoded` identifies the same point list in the Lean core port and the
ACL2 environment decoder, while `scalarWired` supplies the two other EV-3
views. The device port can be formed with `CanonicalDevicePort.ofBytes`.
Its success proofs must transport ACL2's message and first-message readback
into `readMessage` and `readTail`: K and T point encodings, the limb-major
transfer pairs, the curve and link blocks, all SM rounds, and the canonical
response scalars. The reader also interprets the selected credential header
and request context from `env`. `messageHash` interprets the original message
as `OS2IP(SHA256(msg)) mod n` and the group operations must agree on decoded
points. These are byte and group representation contracts across provers.
-/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

/-- The device profile strings used by the registered mode-1 parameter decoder. -/
def deviceProfileBytes : Profile → ByteArray
  | .sharedBit => "draft00-shared-bit".toUTF8
  | .separatePA => "separate-pa".toUTF8

/-- A.7.2.5 parameter bytes for a checked mode-1 configuration. -/
def deviceParamsBytes (profile : Profile) (cfg : TransferConfig) : ByteArray :=
  let label := deviceProfileBytes profile
  ⟨#[1, UInt8.ofNat label.size] ++ label.data ++
    #[UInt8.ofNat cfg.reps, UInt8.ofNat (cfg.bc / 256), UInt8.ofNat (cfg.bc % 256),
      UInt8.ofNat (cfg.bf / 256), UInt8.ofNat (cfg.bf % 256)]⟩

/-- Match the valid registry attribute's width, profile and transfer configuration to the
    canonical compact slot. The `schemaWidth` is the width checked by the registered schema. -/
def DeviceRegistrationMatches (schemaWidth limbs : Nat) (params : ByteArray)
    (profile : Profile) (cfg : TransferConfig) : Prop :=
  schemaWidth = cfg.bx ∧ (cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) ∧
    limbs = 2 * ((256 + cfg.bx - 1) / cfg.bx) ∧ cfg.Valid ∧
    params = deviceParamsBytes profile cfg

namespace CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "DeviceView" => DeviceAnswer profile limbs cfg.reps cfg.bc

/-- Specialize the native four-slot extraction theorem to the constructed setting and socket.
    The device correctness and its key/wiring shape are proved by the canonical adapter. -/
theorem application_joint [DecidableEq Answer] [Inhabited Answer]
    (coreDecoded : ∀ o, ok o = true → core.commitments ((scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded codec (device.statement o)).coreCommitments)
    (scalarWired : ∀ o, ok o = true → ∀ i : Fin 2,
      (∀ b ∈ (plugins i).wire o, b < (core.commitments ((scalar 0).statement o)).length) ∧
        (plugins i).meaning.commits ((scalar i.succ).statement o) =
          ((plugins i).wire o).map (fun b => (core.commitments ((scalar 0).statement o)).getD b 0))
    (schemaWidth : Nat) (k : I.K) (W : Out → Prop)
    (P : OracleComp (NativeMixedSpec (ByteArray × ByteArray) LogicalDeviceKey DeviceView) Out)
    (q : Nat) (hq : IsQueryBoundP P (fun t => isNativeMixedQuery t = true) q) :
    let S := setting (profile := profile) codec scalar device order messageHash pg GT HT ok
    let X := socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins
    let key := keys codec scalar device
    let registered := DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg
    let guard := fun o => (registered ∧ W o) ∧ core.pk ((scalar 0).statement o) = I.pk k
    let nativeWin := nativeAccepts (profile := profile) codec scalar device order messageHash pg GT HT ok guard
    let native := (fun z => nativeWin z.1 z.2) <$>
      (Prod.fst <$> (simulateQ nativeMixedImpl (scanNativeMixed key P)).run
        ((fun _ => none), (fun _ => none)))
    let experiment := FirstAccepting.extract S X.slot (q + 4) (decorateMixed key P)
    (Pr{let b ← native}[b = true] -
      (((q + 4 + 4) * fourEll profile limbs cfg.reps cfg.bc : Nat) : ℝ≥0∞) / Fintype.card Answer ≤
      Pr{let z ← experiment}[∃ o π₂, z.1 = some (o, π₂) ∧ S.ok o = true ∧ (registered ∧ W o.1) ∧
        X.pkOf (S.stmt 0 o) = I.pk k ∧ CompatPairs S X.slot o π₂ ∧ X.JointConclusion k o π₂]) ∧
      expRuns experiment ≤ 1 + ((q + 4 + 4 : Nat) : ℝ≥0∞) := by
  dsimp only
  let good := fun o => DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧ W o
  refine nativeFourSlotJoint _ _ (keys codec scalar device) (rolePayload scalar)
    (setting_hashOf codec scalar device order messageHash pg GT HT ok)
    (keys_role codec scalar device) rfl
    (socket_coreSound codec scalar device order messageHash pg GT HT ok core plugins)
    (socket_plugSound codec scalar device order messageHash pg GT HT ok core plugins)
    (socket_wired codec scalar device order messageHash pg GT HT ok core plugins coreDecoded scalarWired)
    k good _ ?_ P q hq
  intro o a
  exact setting_restricted_accepts (profile := profile) codec scalar device order messageHash pg GT HT ok
    (fun z => good z ∧ core.pk ((scalar 0).statement z) = I.pk k) o a

end CanonicalFourSlot

end DeviceBinding
