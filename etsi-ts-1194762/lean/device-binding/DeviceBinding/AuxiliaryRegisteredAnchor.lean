-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryReplaySite
import DeviceBinding.AuxiliaryTransferAnchor
import DeviceBinding.AuxiliaryXmdAnchor

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot AuxiliaryTrials AuxiliaryXmd

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def supportedFamily (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (log : SigningLog) (F : Family limbs cfg.reps Obs Obs) : Prop :=
  let pass := observePublicPass (profile := profile) pg v parsed wallet
  F ∈ support (signedOutputs outside secret (joinedShake outsideShake x.1)
    (physicalReportClient pass (registeredChoice outsideShake x pass)) log)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem supported_root (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (log : SigningLog) (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (w : World limbs cfg.reps) :
    (F w).1.1.1.binding = selectedRoot pg v (sha outside w) parsed (F w).1.1.1.output :=
  congrArg InnerDigestNative.Observation.binding
    (supported_observations (profile := profile) pg v outside secret outsideShake x parsed wallet log F w supported).1

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- A returned transfer replay on a supported registered run anchors the same
device statement and first message, except for two explicit original-table
SHA collisions. The changed response itself can depend on the public table. -/
theorem registered_transfer_anchor (indexFits : limbs*cfg.reps ≤ 65536) (fits : cfg.bc ≤ 256)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (x : Sample) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (score : PhysicalReport Obs Obs → Bool) (w : World limbs cfg.reps) (j : Fin limbs)
    {T : Nat} (xs : Fin T → TransferBlock cfg.reps) (word : TransferBlock cfg.reps)
    (found : firstPassing (transferTest fits F score (fun p => p.1.1.1.binding) w j) xs = some word) :
    let root := (F w).1.1.1.binding
    let changed : World limbs cfg.reps := (Function.update w.1 (root,j) word,w.2)
    let a := (F w).1.1.1.output
    let b := (F changed).1.1.1.output
    let table := sha outside w
    (∃ s n hn, innerMessage pg v b = deviceMessageAddress s n hn) →
      (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b) ∨
      collideAt table (innerMessage pg v a) (innerMessage pg v b) ∨
      collideAt table (outerInput pg v table parsed a) (outerInput pg v table parsed b) := by
  intro root changed a b table framed
  have same := (transfer_partner_witness profile fits indexFits outside (joinedShake outsideShake x.1)
    F score (fun p => p.1.1.1.binding) w j xs word found).2.1
  have equality := (supported_root (profile := profile) pg v outside secret outsideShake x parsed
    wallet log F supported w).symm.trans (same.symm.trans (supported_root (profile := profile)
    pg v outside secret outsideShake x parsed wallet log F supported changed))
  exact AuxiliaryTransfer.same_anchor_of_transfer_replay pg v indexFits _ w.1 changed.1 parsed a b framed equality

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- A returned registered link or separate-PA partner anchors the same
statement and first message, or yields a concrete inner, outer, or B0 collision. -/
theorem registered_role_anchor (indexFits : limbs*cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (x : Sample) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (F : Family limbs cfg.reps Obs Obs)
    (supported : supportedFamily (profile := profile) pg v outside secret outsideShake x parsed wallet log F)
    (score : PhysicalReport Obs Obs → Bool) (w : World limbs cfg.reps) (r : Option SMRound)
    {U : Nat} (xs : Fin U → BindingDigest) (word : BindingDigest)
    (found : firstPassing (roleTest outside F score (fun p => p.1.1.1.binding) w r) xs = some word) :
    let root := (F w).1.1.1.binding
    let seed := roleRemainder outside w r (b0Key (roleInput r root) (roleDST r))
    let changed := fillRole w r (Function.update (roleTable w r) seed word)
    let a := (F w).1.1.1.output
    let b := (F changed).1.1.1.output
    let table := sha outside w
    (∃ s n hn, innerMessage pg v b = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) →
      (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b) ∨
      collideAt table (innerMessage pg v a) (innerMessage pg v b) ∨
      collideAt table (outerInput pg v table parsed a) (outerInput pg v table parsed b) ∨
      collideAt table (b0Key (roleInput r root) (roleDST r))
        (b0Key (roleInput r (F changed).1.1.1.binding) (roleDST r)) := by
  intro root seed changed a b table framed
  have rootA := supported_root (profile := profile) pg v outside secret outsideShake x parsed wallet log F supported w
  have rootB := supported_root (profile := profile) pg v outside secret outsideShake x parsed wallet log F supported changed
  have tableEq := fill_at_address indexFits outside w r (roleInput r root) word
  change sha outside changed = Function.update table (firstAddress table (roleInput r root) (roleDST r)) word at tableEq
  have site := role_partner_site indexFits outside F score (fun p => p.1.1.1.binding) w r xs word found
  change firstAddress table (roleInput r root) (roleDST r) =
    firstAddress (sha outside changed) (roleInput r (F changed).1.1.1.binding) (roleDST r) at site
  change root = selectedRoot pg v table parsed a at rootA
  change (F changed).1.1.1.binding = selectedRoot pg v (sha outside changed) parsed b at rootB
  rw [rootB,tableEq,rootA] at site ⊢
  exact same_site_anchor_or_collision pg v table r parsed a b word framed site

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
