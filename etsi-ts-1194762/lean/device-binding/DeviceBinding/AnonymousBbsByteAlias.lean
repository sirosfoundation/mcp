-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMatchedSignerWorld

/-! # Forwarding a BBS sibling through an ordinary byte-signing port

For a fixed physical SHA table, the sibling's replacement word is the hash
of a privately chosen byte string. Querying the physical table on a translated
byte string implements the entire virtual SHA function, including at the
replaced address. The same translation preserves exact-message freshness at
any target distinct from both addresses. Independence of the replacement
word on the retained execution is a separate probability obligation.
-/
namespace DeviceBinding.AnonymousEnrollment
open SharedShaXmd SharedShaReplay SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryCommon

/-- Only the selected first-block address is redirected. -/
def forwardBytes (selected aliasKey query : ByteArray) : ByteArray :=
  if query = selected then aliasKey else query

theorem bbsSibling_forwardBytes {n m : Nat} (fits : n*m ≤ 65536)
    (outside : ByteArray → BindingDigest) (w : World n m) (s : SeedTable)
    (d : BindingDigest) (aliasKey query : ByteArray) :
    let physical := sha (bbsOutside outside s) w
    sha (bbsOutside outside (Function.update s d (physical aliasKey))) w query =
      physical (forwardBytes (blockKey d.val 1 bbsTag) aliasKey query) := by
  dsimp only
  rw [bbsSibling_hash_update fits]
  by_cases eq : query = blockKey d.val 1 bbsTag
  · subst query
    rw [Function.update_self]
    simp [forwardBytes]
  · rw [Function.update_of_ne eq]
    simp [forwardBytes, eq]

theorem forwardBytes_target_iff {selected aliasKey target : ByteArray}
    (hs : selected ≠ target) (ha : aliasKey ≠ target) (msg : ByteArray) :
    forwardBytes selected aliasKey msg = target ↔ msg = target := by
  by_cases eq : msg = selected <;> simp [eq, forwardBytes, hs, ha]

/-- The selected device's physical log labels the calls with the bytes sent
to the signer. Original-message freshness is invariant under that relabeling. -/
theorem forwardBytes_messageFresh {selected aliasKey target : ByteArray}
    (hs : selected ≠ target) (ha : aliasKey ≠ target) (log : Signing.Log P256Scalar ByteArray) :
    Signing.MessageFresh (log.map (fun entry => (forwardBytes selected aliasKey entry.1, entry.2))) target ↔
      Signing.MessageFresh log target := by
  simp [Signing.MessageFresh, List.mem_map, forwardBytes_target_iff hs ha]

/-- The same equivalence holds for the full-log strong forgery test, including
the comparison of the signature up to sign. -/
theorem forwardBytes_signatureFresh {selected aliasKey target : ByteArray}
    (hs : selected ≠ target) (ha : aliasKey ≠ target) (log : Signing.Log P256Scalar ByteArray)
    (signature : Signing.Signature P256Scalar) :
    Signing.Fresh (log.map (fun entry => (forwardBytes selected aliasKey entry.1, entry.2))) target signature ↔
      Signing.Fresh log target signature := by
  simp [Signing.Fresh, List.mem_map, forwardBytes_target_iff hs ha]

end DeviceBinding.AnonymousEnrollment
