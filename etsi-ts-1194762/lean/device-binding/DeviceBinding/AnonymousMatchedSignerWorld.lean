-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsSeeds
import DeviceBinding.AuxiliaryScoredDevice

/-! # Signing digests across a BBS sibling

Changing one BBS seed changes exactly one publicly addressable SHA cell.
The registered framed device message misses this cell. The unrestricted
signer's byte interface can still address that exact cell.
-/

namespace DeviceBinding.AnonymousEnrollment
open SharedShaXmd SharedShaReplay SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryCommon

variable {n m : Nat}

/-- The BBS sibling differs from its original at exactly the selected block
(up to the case where the newly drawn block equals the old block). -/
theorem bbsSibling_hash_update (fits : n*m ≤ 65536) (outside : ByteArray → BindingDigest)
    (w : World n m) (s : SeedTable) (d word : BindingDigest) :
    sha (bbsOutside outside (Function.update s d word)) w =
      Function.update (sha (bbsOutside outside s) w) (blockKey d.val 1 bbsTag) word := by
  rw [sha_bbsOutside fits, sha_bbsOutside fits, join_update]

/-- At the public bytes admissible to an unrestricted signing port, the
two signer representatives can genuinely differ. -/
theorem bbsSibling_signing_representative_ne (fits : n*m ≤ 65536) (outside : ByteArray → BindingDigest)
    (w : World n m) (s : SeedTable) (d word : BindingDigest)
    (different : InnerDigestSigning.p256Representative word ≠ InnerDigestSigning.p256Representative (s d)) :
    let msg := blockKey d.val 1 bbsTag
    InnerDigestSigning.p256Representative (sha (bbsOutside outside (Function.update s d word)) w msg) ≠
      InnerDigestSigning.p256Representative (sha (bbsOutside outside s) w msg) := by
  intro msg
  rw [bbsSibling_hash_update fits, sha_bbsOutside fits]
  simpa only [msg, Function.update_self, joinFirst, (readFirst_spec bbsTag _ d).mpr rfl] using different

/-- On the registered, nonce-framed device message the same BBS sibling
does preserve the actual original digest. -/
theorem bbsSibling_deviceMessage (fits : n*m ≤ 65536) (outside : ByteArray → BindingDigest)
    (w : World n m) (s : SeedTable) (d word : BindingDigest) (statement nonce holder : ByteArray)
    (hn : 16 ≤ nonce.size) (hh : 32 ≤ holder.size) :
    let msg := deviceMessageAddress statement nonce holder
    sha (bbsOutside outside (Function.update s d word)) w msg = sha (bbsOutside outside s) w msg := by
  intro msg
  rw [bbsSibling_hash_update fits, Function.update_of_ne (deviceMessage_ne_xmdBlock statement nonce holder
    hn hh d.val 1 bbsTag bbsTag_public)]

end DeviceBinding.AnonymousEnrollment
