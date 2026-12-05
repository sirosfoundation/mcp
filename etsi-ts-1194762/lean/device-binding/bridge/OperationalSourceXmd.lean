-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OperationalPublicReader
import DeviceBinding.PublicXmdWireEncoding

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Acquire the three source SHA cells in dependency order. The returned
    trace carries the existing typed replies from the original ports. -/
def sourceXmdReadTrace (message dst : ByteArray) : OracleComp VerifierReads VerifierReads.QueryLog := do
  if dst.size > 255 then
    pure []
  else
    let key0 := b0Key message dst
    let b0 ← VerifierReads.query (.inl key0)
    let key1 := blockKey b0.val 1 dst
    let b1 ← VerifierReads.query (.inl key1)
    let key2 := blockKey (b0.val ^^^ b1.val) 2 dst
    let b2 ← VerifierReads.query (.inl key2)
    pure [⟨.inl key0,b0⟩, ⟨.inl key1,b1⟩, ⟨.inl key2,b2⟩]

/-- Every continuation uses the original reply as its input to the
    next address, including the XOR at the third block. -/
def fixedSourceXmdReadTrace (table : ByteArray → BindingDigest) (message dst : ByteArray) :
    VerifierReads.QueryLog :=
  if dst.size > 255 then [] else
    let key0 := b0Key message dst
    let b0 := table key0
    let key1 := blockKey b0.val 1 dst
    let b1 := table key1
    let key2 := blockKey (b0.val ^^^ b1.val) 2 dst
    [⟨.inl key0,b0⟩, ⟨.inl key1,b1⟩, ⟨.inl key2,table key2⟩]

theorem sourceXmdReadTrace_eval (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message dst : ByteArray) :
    evalVerifierReads table shake (sourceXmdReadTrace message dst) = fixedSourceXmdReadTrace table message dst := by
  by_cases oversized : dst.size > 255
  · simp only [sourceXmdReadTrace, fixedSourceXmdReadTrace, ite_eq_left oversized, evalVerifierReads, simulateQ_pure]
    rfl
  · simp only [sourceXmdReadTrace, fixedSourceXmdReadTrace, ite_eq_right oversized, evalVerifierReads,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, pure_bind]
    rfl

/-- The trace contains the three original primitive addresses in order.
    Their exact source octet layouts are `b0Key_octets` and `blockKey_octets`. -/
theorem sourceXmdAcquiredKeys (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message dst : ByteArray) (admissible : dst.size ≤ 255) :
    let key0 := b0Key message dst
    let b0 := table key0
    let key1 := blockKey b0.val 1 dst
    let b1 := table key1
    let key2 := blockKey (b0.val ^^^ b1.val) 2 dst
    (evalVerifierReads table shake (sourceXmdReadTrace message dst)).map (fun q => q.1) =
      [.inl key0, .inl key1, .inl key2] := by
  intro key0 b0 key1 b1 key2
  rw [sourceXmdReadTrace_eval]
  simp only [fixedSourceXmdReadTrace, ite_eq_right (Nat.not_lt.mpr admissible)]
  rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.sourceXmdAcquiredKeys
