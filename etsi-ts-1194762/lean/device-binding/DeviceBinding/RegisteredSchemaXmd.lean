-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PublicXmdWireEncoding

namespace DeviceBinding.SharedShaXmd
open AcceptedTranscript

/-- A valid A.7.1.4 schema SHA transcript ends in zero. Each of the
    three original SHA keys of a short-DST XMD ends in the DST length. -/
theorem registeredSchema_ne_xmd_keys (key msg dst : ByteArray)
    (schemaTail : (octets key).getLast? = some 0)
    (tag : 0 < dst.size ∧ dst.size < 256) :
    b0Key msg dst ≠ key ∧ ∀ seed round, blockKey seed round dst ≠ key := by
  have nzero : UInt8.ofNat dst.size ≠ 0 := by
    intro heq
    have h := congrArg UInt8.toNat heq
    change dst.size % 256 = 0 at h
    rw [Nat.mod_eq_of_lt tag.2] at h
    exact (Nat.ne_of_gt tag.1) h
  constructor
  · intro eq
    rw [← eq, b0Key_octets] at schemaTail
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at schemaTail
    exact nzero (Option.some.inj schemaTail)
  · intro seed round eq
    rw [← eq, blockKey_octets] at schemaTail
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at schemaTail
    exact nzero (Option.some.inj schemaTail)

/-- The SHA table may contain the genuine previously published schema
    reply. Replacing just that cell preserves the whole numerical XMD
    expansion, including both reply-dependent block addresses. -/
theorem fixedExpand_update_registeredSchema (table : ByteArray → BindingDigest)
    (key msg dst : ByteArray) (digest : BindingDigest)
    (schemaTail : (octets key).getLast? = some 0)
    (tag : 0 < dst.size ∧ dst.size < 256) :
    fixedExpand (Function.update table key digest) msg dst = fixedExpand table msg dst := by
  obtain ⟨b0, block⟩ := registeredSchema_ne_xmd_keys key msg dst schemaTail tag
  simp [fixedExpand, Function.update_of_ne b0, Function.update_of_ne (block _ _)]

end DeviceBinding.SharedShaXmd
