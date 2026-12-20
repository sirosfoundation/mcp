-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryXmdFirstBlock
import DeviceBinding.ShakeForkRegisteredCounting
import DeviceBinding.ShakeForkAnchor
import DeviceBinding.SharedShaReplayMessage

/-! A changed first XMD output block preserves both seed queries. A second
accepted output at the same first-block address therefore has the same
registered digest or exhibits a SHA collision on the original raw table. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryXmd
open SharedShaXmd ShakeFork

def roleInput (round : Option SMRound) (root : BindingDigest) : ByteArray :=
  match round with
  | none => frame (deviceDST "link-challenge") (digestFields root)
  | some i => frame (deviceDST "pa-challenge") (digestFields root ++ [("round", be 2 i.val)])

def roleDST (round : Option SMRound) : ByteArray :=
  match round with
  | none => deviceFieldDST 1
  | some _ => deviceFieldDST 2

/-- This byte input is the actual link or chosen point-addition call. -/
theorem role_derivation (limbs reps : Nat) (round : Option SMRound) (root : BindingDigest) :
    derivationAddress (limbs := limbs) (reps := reps) root
        (match round with | none => .inr (.inr (.inl ())) | some i => .inr (.inr (.inr (.inr i)))) =
      .xmd (roleInput round root) (roleDST round) := by
  cases round <;> rfl

private theorem roleInput_injective (round : Option SMRound) : Function.Injective (roleInput round) := by
  let tag := match round with | none => deviceDST "link-challenge" | some _ => deviceDST "pa-challenge"
  let extra := match round with | none => [] | some i => [("round", be 2 i.val)]
  let fields := fun (d : BindingDigest) => digestFields d ++ extra
  let shape := match round with | none => [("M",32)] | some _ => [("M",32),("round",2)]
  have read (d : BindingDigest) :
      readFrameWords tag shape (roleInput round d) = (fields d).map Prod.snd := by
    have form : roleInput round d = frame tag (fields d) := by cases round <;> rfl
    have widths : shape = (fields d).map (fun (name,v) => (name,v.size)) := by
      cases round <;> simp [shape,fields,digestFields,extra,be_size]
    rw [form, widths, readFrameWords_frame]
  intro d e h
  have pair := (read d).symm.trans ((congrArg (readFrameWords tag shape) h).trans (read e))
  have eq : be 32 d.val = be 32 e.val := List.cons.inj pair |>.1
  simpa only [digestFromBE_be] using congrArg digestFromBE eq

/-- The selected B1 byte key identifies the underlying binding digest even
after an auxiliary replacement, except for an explicit B0 collision in
the original SHA table. Each candidate can adapt its output to the replay. -/
theorem same_site_root_or_collision (sha : ByteArray → BindingDigest) (round : Option SMRound)
    (a b : BindingDigest) (replacement : BindingDigest)
    (same : firstAddress sha (roleInput round a) (roleDST round) =
      firstAddress (Function.update sha (firstAddress sha (roleInput round a) (roleDST round)) replacement)
        (roleInput round b) (roleDST round)) :
    a = b ∨ collideAt sha (b0Key (roleInput round a) (roleDST round)) (b0Key (roleInput round b) (roleDST round)) := by
  let dst := roleDST round
  let x := roleInput round a
  let y := roleInput round b
  change blockKey (sha (b0Key x dst)).val 1 dst =
    blockKey ((Function.update sha (blockKey (sha (b0Key x dst)).val 1 dst) replacement) (b0Key y dst)).val 1 dst at same
  rw [Function.update_of_ne (b0Key_ne_blockKey y dst _ 1)] at same
  have answer := blockKey_digest_injective 1 dst same
  by_cases eq : b0Key x dst = b0Key y dst
  · exact Or.inl (roleInput_injective round (b0Key_injective dst eq))
  · exact Or.inr ⟨eq,answer⟩

open Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Returning to the original first-block address ties the replay to the
original statement and first message. The three exceptional pairs are explicit
SHA inputs on the unmodified table. Only the replay signing message needs the
Annex framing and nonce-size premises. -/
theorem same_site_anchor_or_collision (sha : ByteArray → BindingDigest) (round : Option SMRound)
    (parsed : ParsedBindingTail pg v) (a b : Out) (word : BindingDigest)
    (message : ∃ s n hn, innerMessage pg v b = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    let root := selectedRoot pg v sha parsed a
    let address := firstAddress sha (roleInput round root) (roleDST round)
    let replay := Function.update sha address word
    let next := selectedRoot pg v replay parsed b
    address = firstAddress replay (roleInput round next) (roleDST round) →
      (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b) ∨
      collideAt sha (innerMessage pg v a) (innerMessage pg v b) ∨
      collideAt sha (outerInput pg v sha parsed a) (outerInput pg v sha parsed b) ∨
      collideAt sha (b0Key (roleInput round root) (roleDST round)) (b0Key (roleInput round next) (roleDST round)) := by
  intro root address replay next same
  obtain ⟨s,n,hn,shape,nsize,hsize⟩ := message
  have known : roleDST round ∈ publicXmdTags := by
    cases round with
    | none => exact (by decide : deviceFieldDST 1 ∈ publicXmdTags)
    | some _ => exact (by decide : deviceFieldDST 2 ∈ publicXmdTags)
  have inner : replay (innerMessage pg v b) = sha (innerMessage pg v b) := by
    rw [shape]
    exact Function.update_of_ne (deviceMessage_ne_xmdBlock s n hn nsize hsize _ 1 _ known) ..
  have stable : next = selectedRoot pg v sha parsed b := by
    dsimp only [next, selectedRoot]
    rw [inner]
    exact Function.update_of_ne (binding_not_xmd_block _ _ _ 1 _ known) ..
  rcases same_site_root_or_collision sha round root next word same with rootEq | coll
  · rcases sameRoot_anchor_or_collision pg v sha parsed a b (rootEq.trans stable) with anchored | innerColl | outerColl
    · exact Or.inl anchored
    · exact Or.inr (Or.inl innerColl)
    · exact Or.inr (Or.inr (Or.inl outerColl))
  · exact Or.inr (Or.inr (Or.inr coll))

end DeviceBinding.SharedShaReplay.AuxiliaryXmd
