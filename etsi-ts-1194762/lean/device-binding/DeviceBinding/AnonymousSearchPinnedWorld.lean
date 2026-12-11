-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchAuxiliaryReadback

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTransfer
set_option maxRecDepth 8192
variable {limbs reps : Nat}

def fillSHA (history : Cache) (table : ByteArray → BindingDigest) : ByteArray → BindingDigest :=
  fun k => (history k).getD (table k)

def fillSeeds (history : Cache) (dst : ByteArray) (t : SeedTable) : SeedTable :=
  fun d => (history (blockKey d.val 1 dst)).getD (t d)

def fillBlocks (history : Cache) (b : Blocks limbs reps) : Blocks limbs reps :=
  fun (d,j) i => (history (transferAddress d j i)).getD (b (d,j) i)

def fillWorld (history : Cache) (w : World limbs reps) : World limbs reps :=
  (fillBlocks history w.1,fillSeeds history (deviceFieldDST 1) w.2.1,fillSeeds history (deviceFieldDST 2) w.2.2)

private theorem fillFirst (c : Cache) (ext : ByteArray → BindingDigest) (dst : ByteArray) (s : SeedTable) :
    fillSHA c (joinFirst ext dst s) = joinFirst (fillSHA c ext) dst (fillSeeds c dst s) := by
  funext k
  cases h : readFirst dst k with
  | none => simp [fillSHA,joinFirst,h]
  | some d =>
    have key := (readFirst_spec dst k d).mp h
    simp only [fillSHA,joinFirst,fillSeeds,h]
    rw [key]

private theorem fillTransfer (fits : limbs*reps ≤ 65536) (c : Cache) (ext : ByteArray → BindingDigest) (t : Blocks limbs reps) :
    fillSHA c (joined ext t) = joined (fillSHA c ext) (fillBlocks c t) := by
  funext k
  cases h : readTransfer limbs reps k with
  | none => simp [fillSHA,joined,h]
  | some site =>
    obtain ⟨d,j,i⟩ := site
    have key := (readTransfer_spec fits k d j i).mp h
    simp only [fillSHA,joined,h,fillBlocks]
    rw [key]

/-- Every prior physical byte read appears in precisely the corresponding
canonical coordinate or outside cell. This factorization also holds for
partially read rows of a transfer limb. -/
theorem fillWorld_sha (fits : limbs*reps ≤ 65536) (c : Cache) (ext : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs reps) :
    fillSHA c (sha (bbsOutside ext s) w) =
      sha (bbsOutside (fillSHA c ext) (fillSeeds c bbsTag s)) (fillWorld c w) := by
  simp only [AuxiliaryCommon.sha,bbsOutside,fillTransfer fits,fillFirst,fillWorld]

theorem fillSeeds_update (c : Cache) (dst : ByteArray) (s : SeedTable) (k v : BindingDigest)
    (fresh : c (blockKey k.val 1 dst) = none) :
    fillSeeds c dst (Function.update s k v) = Function.update (fillSeeds c dst s) k v := by
  funext j
  by_cases eq : j = k <;> simp_all [fillSeeds]

theorem fillBlocks_update (c : Cache) (t : Blocks limbs reps) (d : BindingDigest) (j : Fin limbs)
    (word : TransferBlock reps) (fresh : ∀ i : Fin reps, c (transferAddress d j i) = none) :
    fillBlocks c (Function.update t (d,j) word) = Function.update (fillBlocks c t) (d,j) word := by
  funext k i
  obtain ⟨e,u⟩ := k
  by_cases eq : (e,u) = (d,j)
  · cases eq
    simp [fillBlocks,fresh]
  · simp [fillBlocks,Function.update_of_ne eq]

theorem fillWorld_transfer (c : Cache) (w : World limbs reps) (d : BindingDigest) (j : Fin limbs)
    (word : TransferBlock reps) (fresh : ∀ i : Fin reps, c (transferAddress d j i) = none) :
    fillWorld c (transferWorld w d j word) = transferWorld (fillWorld c w) d j word := by
  simp only [fillWorld,transferWorld,fillBlocks_update c _ _ _ _ fresh]

theorem fillWorld_XMD (c : Cache) (w : World limbs reps) (r : Option SMRound) (k v : BindingDigest)
    (fresh : c (blockKey k.val 1 (roleDST r)) = none) :
    fillWorld c (fillRole w r (Function.update (roleTable w r) k v)) =
      fillRole (fillWorld c w) r (Function.update (roleTable (fillWorld c w) r) k v) := by
  cases r <;> simp only [roleDST] at fresh <;> simp only [roleTable,fillRole,fillWorld] <;> rw [fillSeeds_update _ _ _ _ _ fresh]

private theorem outsideCell (fits : limbs*reps ≤ 65536) (ext : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs reps) (k : ByteArray)
    (tr : ∀ d (j : Fin limbs) (t : Fin reps), k ≠ transferAddress d j t)
    (first : ∀ tag ∈ publicXmdTags, ∀ h : Nat, k ≠ blockKey h 1 tag) :
    sha (bbsOutside ext s) w k = ext k := by
  have ht : readTransfer limbs reps k = none := by
    cases read : readTransfer limbs reps k with
    | none => rfl
    | some site =>
      obtain ⟨d,j,t⟩ := site
      exact (tr d j t ((readTransfer_spec fits k d j t).mp read)).elim
  have hf (tag : ByteArray) (known : tag ∈ publicXmdTags) : readFirst tag k = none := by
    cases read : readFirst tag k with
    | none => rfl
    | some d => exact (first tag known d.val ((readFirst_spec tag k d).mp read)).elim
  have known (i : Fin 3) : deviceFieldDST i ∈ publicXmdTags := List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  simp only [AuxiliaryCommon.sha,joined,ht,bbsOutside,joinFirst,hf bbsTag bbsTag_public,
    hf (deviceFieldDST 1) (known 1),hf (deviceFieldDST 2) (known 2)]

private theorem outsideB0 (fits : limbs*reps ≤ 65536) (ext : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs reps) (msg dst : ByteArray) (known : dst ∈ publicXmdTags) :
    sha (bbsOutside ext s) w (b0Key msg dst) = ext (b0Key msg dst) := by
  apply outsideCell fits _ _ _ _
  · exact fun d j i => (transferAddress_ne_b0 d j i msg dst).symm
  · intro tag member h
    have dsize := (registeredBlockSize known).1
    have tsize := (registeredBlockSize member).1
    exact b0Key_ne_blockKey_normalized msg dst tag h 1 (by omega) (by omega)

private theorem outsideB2 (fits : limbs*reps ≤ 65536) (ext : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs reps) (h : Nat) (dst : ByteArray) (known : dst ∈ publicXmdTags) :
    sha (bbsOutside ext s) w (blockKey h 2 dst) = ext (blockKey h 2 dst) := by
  apply outsideCell fits _ _ _ _
  · exact fun d j i => (transfer_not_xmd_block d j i h 2 dst known).symm
  · exact fun tag _ seed => (blockKeys_round_ne seed h tag dst).symm

/-- The non-role bytes already use the exposed prefix, including any earlier
B0 and B2 reads. Thus a field or BBS XMD lookup is unaffected by completing
all prior bytes precisely when its selected B1 is free (or agrees). -/
theorem fillWorld_expand (fits : limbs*reps ≤ 65536) (c : Cache) (ext : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs reps) (msg dst : ByteArray) (known : dst ∈ publicXmdTags) :
    let table := sha (bbsOutside (fillSHA c ext) s) w
    c (firstAddress table msg dst) = none →
      fixedExpand (fillSHA c table) msg dst = fixedExpand table msg dst := by
  intro table fresh
  have keep (k : ByteArray) (agrees : table k = fillSHA c ext k) :
      fillSHA c table k = table k := by
    unfold fillSHA at agrees ⊢
    cases h : c k <;> simp_all
  have b0 := keep (b0Key msg dst) (outsideB0 fits _ s w msg dst known)
  have b2 (h : Nat) := keep (blockKey h 2 dst) (outsideB2 fits _ s w h dst known)
  have b1 : fillSHA c table (firstAddress table msg dst) = table (firstAddress table msg dst) := by
    simp [fillSHA,fresh]
  unfold fixedExpand
  rw [b0]
  change output (fillSHA c table (firstAddress table msg dst))
      (fillSHA c table (blockKey ((table (b0Key msg dst)).val ^^^ (fillSHA c table (firstAddress table msg dst)).val) 2 dst)) = _
  rw [b1,b2]
  rfl

theorem fillSHA_update (c : Cache) (table : ByteArray → BindingDigest) (k : ByteArray)
    (v : BindingDigest) (fresh : c k = none) :
    fillSHA c (Function.update table k v) = Function.update (fillSHA c table) k v := by
  funext j
  by_cases eq : j = k <;> simp_all [fillSHA]

theorem fillWorld_firstAddress (fits : limbs*reps ≤ 65536) (c : Cache) (ext : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs reps) (msg dst : ByteArray) (known : dst ∈ publicXmdTags) :
    let table := sha (bbsOutside (fillSHA c ext) s) w
    firstAddress (fillSHA c table) msg dst = firstAddress table msg dst := by
  intro table
  have b0 := outsideB0 fits (fillSHA c ext) s w msg dst known
  change table (b0Key msg dst) = _ at b0
  unfold firstAddress
  congr 2
  unfold fillSHA at b0 ⊢
  cases h : c (b0Key msg dst) <;> simp_all

theorem fillWorld_transferWords {bits : Nat} (fitsBits : bits ≤ 256) (c : Cache) (p : Profile)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (d : BindingDigest)
    (j : Fin limbs) (fresh : ∀ i : Fin reps, c (transferAddress d j i) = none) :
    (projectedWords (reps := reps) p bits fitsBits (fillSHA c table) shake d).transfer j =
      (projectedWords (reps := reps) p bits fitsBits table shake d).transfer j := by
  funext i
  change (splitRawWord bits (by omega) (prefixWord (by decide : 256 ≤ 384) (fillSHA c table (transferAddress d j i)))).1 = _
  rw [show fillSHA c table (transferAddress d j i) = table (transferAddress d j i) by simp [fillSHA,fresh]]
  rfl

end DeviceBinding.AnonymousEnrollment.Search
