-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OperationalCredentialReads
import DeviceBinding.SharedShaReplayNative

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd

/-- Source data needed to form the device message, binding address and
    original public challenge roles after the credential reads. -/
structure SourceDeviceReadPlan where
  key : LogicalDeviceKey
  profile : Profile
  limbs : Nat
  reps : Nat

namespace SourceDeviceReadPlan

private def addr (plan : SourceDeviceReadPlan) (root : BindingDigest) :
    DeviceDerivationAddress plan.limbs plan.reps → DerivationCall :=
  derivationAddress root

def smBits (plan : SourceDeviceReadPlan) (root : BindingDigest) : DerivationCall :=
  plan.addr root (.inr (.inr (.inr (.inl ()))))

def transfers (plan : SourceDeviceReadPlan) (root : BindingDigest) : List DerivationCall :=
  (List.ofFn fun j : Fin plan.limbs =>
    List.ofFn fun t : Fin plan.reps => plan.addr root (.inl (j,t))).flatten

def paCalls (plan : SourceDeviceReadPlan) (root : BindingDigest) : List DerivationCall :=
  List.ofFn fun i : SMRound => plan.addr root (.inr (.inr (.inr (.inr i))))

def curveAndLink (plan : SourceDeviceReadPlan) (root : BindingDigest) : List DerivationCall :=
  [plan.addr root (.inr (.inl ())), plan.addr root (.inr (.inr (.inl ())))]

/-- Source role order. The observation and challenge calls share the
    SM_BITS cell, and the separate profile adds its original PA rows. -/
def challengeCalls (plan : SourceDeviceReadPlan) (root : BindingDigest) : List DerivationCall :=
  let pa := match plan.profile with
    | .sharedBit => []
    | .separatePA => plan.paCalls root
  plan.transfers root ++ [plan.smBits root] ++ pa ++ plan.curveAndLink root

theorem challengeCalls_sharedBit (plan : SourceDeviceReadPlan) (root : BindingDigest)
    (profile : plan.profile = .sharedBit) :
    plan.challengeCalls root = plan.transfers root ++ [plan.smBits root] ++ plan.curveAndLink root := by
  simp [challengeCalls, profile]

theorem challengeCalls_separatePA (plan : SourceDeviceReadPlan) (root : BindingDigest)
    (profile : plan.profile = .separatePA) :
    plan.challengeCalls root = plan.transfers root ++ [plan.smBits root] ++ plan.paCalls root ++ plan.curveAndLink root := by
  simp [challengeCalls, profile]

end SourceDeviceReadPlan

private def readDerivationCell (cache : VerifierReadAlists) : DerivationCall → OracleComp VerifierReads VerifierReadAlists
  | .sha256 key => SourceReaderStep.readBatch cache [key.data.toList] []
  | .shake128 key => SourceReaderStep.readBatch cache [] [key.data.toList]
  | .xmd message dst => do
    let rows ← sourceXmdReadTrace message dst
    pure (cache.append (verifierReadAlists rows))

private def fixedDerivationCell (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) : DerivationCall → VerifierReadAlists
  | .sha256 key => SourceReaderStep.fixedBatch sha shake cache [key.data.toList] []
  | .shake128 key => SourceReaderStep.fixedBatch sha shake cache [] [key.data.toList]
  | .xmd message dst => cache.append (verifierReadAlists (fixedSourceXmdReadTrace sha message dst))

private theorem readDerivationCell_eval (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) (call : DerivationCall) :
    evalVerifierReads sha shake (readDerivationCell cache call) = fixedDerivationCell sha shake cache call := by
  cases call with
  | sha256 key => exact SourceReaderStep.readBatch_eval sha shake cache [key.data.toList] []
  | shake128 key => exact SourceReaderStep.readBatch_eval sha shake cache [] [key.data.toList]
  | xmd msg dst =>
    rw [readDerivationCell, fixedDerivationCell, evalVerifierReads_bind, sourceXmdReadTrace_eval]
    rfl

private theorem eval_sourceFold {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (next : VerifierReadAlists → A → OracleComp VerifierReads VerifierReadAlists)
    (fixed : VerifierReadAlists → A → VerifierReadAlists)
    (agrees : ∀ cache a, evalVerifierReads sha shake (next cache a) = fixed cache a)
    (cache : VerifierReadAlists) (items : List A) :
    evalVerifierReads sha shake (items.foldlM next cache) = items.foldl fixed cache := by
  induction items generalizing cache with
  | nil => rfl
  | cons item items ih =>
    rw [List.foldlM_cons, evalVerifierReads_bind, agrees, List.foldl_cons]
    exact ih _

private def sourceDeviceReadRoot (key : LogicalDeviceKey) :
    OracleComp VerifierReads (BindingDigest × VerifierReads.QueryLog) := do
  let inner ← VerifierReads.query (.inl key.1)
  let binding := bindingAddress inner key.2
  let root ← VerifierReads.query (.inl binding)
  pure (root, [⟨.inl key.1,inner⟩, ⟨.inl binding,root⟩])

private def fixedSourceDeviceReadRoot (sha : ByteArray → BindingDigest) (key : LogicalDeviceKey) :
    BindingDigest × VerifierReads.QueryLog :=
  let inner := sha key.1
  let binding := bindingAddress inner key.2
  let root := sha binding
  (root, [⟨.inl key.1,inner⟩, ⟨.inl binding,root⟩])

private theorem sourceDeviceReadRoot_eval (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (key : LogicalDeviceKey) :
    evalVerifierReads sha shake (sourceDeviceReadRoot key) = fixedSourceDeviceReadRoot sha key := by
  simp only [sourceDeviceReadRoot, fixedSourceDeviceReadRoot, evalVerifierReads, simulateQ_bind,
    simulateQ_pure, simulateQ_spec_query, pure_bind]
  rfl

/-- The plan supplies byte inputs and public dimensions. The two SHA
    observations and every derived reply come from the read-only oracle. -/
def sourceDeviceReads (cache : VerifierReadAlists) (plan : SourceDeviceReadPlan) :
    OracleComp VerifierReads VerifierReadAlists := do
  let (root, trace) ← sourceDeviceReadRoot plan.key
  (plan.smBits root :: plan.challengeCalls root).foldlM readDerivationCell (cache.append (verifierReadAlists trace))

def fixedSourceDeviceReads (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) (plan : SourceDeviceReadPlan) : VerifierReadAlists :=
  let (root, trace) := fixedSourceDeviceReadRoot sha plan.key
  (plan.smBits root :: plan.challengeCalls root).foldl (fixedDerivationCell sha shake) (cache.append (verifierReadAlists trace))

theorem sourceDeviceReads_eval (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) (plan : SourceDeviceReadPlan) :
    evalVerifierReads sha shake (sourceDeviceReads cache plan) = fixedSourceDeviceReads sha shake cache plan := by
  rw [sourceDeviceReads, evalVerifierReads_bind, sourceDeviceReadRoot_eval]
  exact eval_sourceFold sha shake readDerivationCell (fixedDerivationCell sha shake) (readDerivationCell_eval sha shake) _ _

/-- Pure projections of the source request, parser and final verifier.
    The device plans are built only after the credential cache exists.
    The final operation reads that cache and the acquired device cells. -/
structure StagedFullSourceProgram (Result : Type) where
  registered : Bool
  credentials : SourceCredentialReadPlan
  deviceSlots : VerifierReadAlists → List (Option SourceDeviceReadPlan)
  selectedPlugin : Nat
  finish : VerifierReadAlists → Option Result

namespace StagedFullSourceProgram

variable {Result : Type}

/-- Source slot order and its final selected preparation. Every slot
    carries its device plan when its source preparation reaches reads. -/
def devices (program : StagedFullSourceProgram Result) (cache : VerifierReadAlists) : List SourceDeviceReadPlan :=
  let slots := program.deviceSlots cache
  slots.filterMap id ++ (slots[program.selectedPlugin]?).join.toList

theorem devices_of_selected (program : StagedFullSourceProgram Result) (cache : VerifierReadAlists)
    (selected : SourceDeviceReadPlan)
    (fromSlot : (program.deviceSlots cache)[program.selectedPlugin]? = some (some selected)) :
    program.devices cache = (program.deviceSlots cache).filterMap id ++ [selected] := by
  simp [devices, fromSlot]

def acquire (program : StagedFullSourceProgram Result) : OracleComp VerifierReads VerifierReadAlists := do
  let credentialRows ← sourceCredentialReads program.credentials ⟨[], []⟩
  (program.devices credentialRows).foldlM sourceDeviceReads credentialRows

def fixedAcquire (program : StagedFullSourceProgram Result)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) : VerifierReadAlists :=
  let credentialRows := fixedSourceCredentialReads program.credentials sha shake ⟨[], []⟩
  (program.devices credentialRows).foldl (fixedSourceDeviceReads sha shake) credentialRows

theorem acquire_eval (program : StagedFullSourceProgram Result)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    evalVerifierReads sha shake program.acquire = program.fixedAcquire sha shake := by
  rw [acquire, evalVerifierReads_bind, sourceCredentialReads_eval]
  exact eval_sourceFold sha shake sourceDeviceReads (fixedSourceDeviceReads sha shake)
    (sourceDeviceReads_eval sha shake) _ _

/-- Run the original-stage public reads and evaluate the final operation
    once. The result is produced with structural recursion over finite
    lists of reads, including rejection at the unregistered slot. -/
def read (program : StagedFullSourceProgram Result) : OracleComp VerifierReads (Option Result) :=
  if program.registered then program.finish <$> program.acquire else pure none

theorem read_eval (program : StagedFullSourceProgram Result)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    evalVerifierReads sha shake program.read =
      if program.registered then program.finish (program.fixedAcquire sha shake) else none := by
  unfold read
  split
  · have reads := program.acquire_eval sha shake
    simp only [evalVerifierReads, simulateQ_map] at reads ⊢
    rw [reads]
    rfl
  · rfl

def readTarget (program : StagedFullSourceProgram Result) (target : Result → ByteArray) :
    OracleComp VerifierReads (Option ByteArray) := Option.map target <$> program.read

theorem readTarget_eval (program : StagedFullSourceProgram Result) (target : Result → ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    evalVerifierReads sha shake (program.readTarget target) =
      (if program.registered then program.finish (program.fixedAcquire sha shake) else none).map target := by
  have result := program.read_eval sha shake
  simp only [readTarget, evalVerifierReads, simulateQ_map] at result ⊢
  rw [result]
  rfl

end StagedFullSourceProgram

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.StagedFullSourceProgram.readTarget_eval
