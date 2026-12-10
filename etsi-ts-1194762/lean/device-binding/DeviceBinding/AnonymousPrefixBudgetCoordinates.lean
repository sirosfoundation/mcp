-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetExecution
import DeviceBinding.AuxiliaryXmdAnchor

/-! # Prefix pins at the physical BBS and device coordinates -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def firstFrameDigest (dst : ByteArray) (label : String) (key : ByteArray) : Option BindingDigest :=
  (readFrameWords dst [(label, 32)] key).head?.map digestFromBE

private theorem firstFrameDigest_frame (dst : ByteArray) (label : String) (root : BindingDigest)
    (rest : List (String × ByteArray)) :
    firstFrameDigest dst label (frame dst ((label, be 32 root.val) :: rest)) = some root := by
  let fields := (label, be 32 root.val) :: rest
  have one : (readFrameWords dst [(label, 32)] (frame dst fields)).head? =
      (readFrameWords dst (fields.map fun (name, value) => (name, value.size)) (frame dst fields)).head? := by
    simp only [fields, List.map_cons, be_size]
    rfl
  rw [firstFrameDigest, one, readFrameWords_frame]
  simp [fields, digestFromBE_be]

private def bindingInnerCandidate (key : ByteArray) : Option BindingDigest :=
  firstFrameDigest (deviceDST "hashed-binding-challenge") "message_digest" key

private theorem bindingInnerCandidate_address (inner : BindingDigest) (tail : DeviceBindingTailBytes) :
    bindingInnerCandidate (bindingAddress inner tail) = some inner :=
  firstFrameDigest_frame _ _ _ _

private def fieldLabel : Fin 3 → String :=
  Fin.cases "on-curve-challenge" (Fin.cases "link-challenge" (fun _ => "pa-challenge"))

/-- Registered field inputs are separated by their actual field hash domains.
Only the separate PA domain appends the round to the field frame. -/
def prefixFieldPayload (tag : Fin 3) (round : SMRound) (root : BindingDigest) : ByteArray :=
  frame (deviceDST (fieldLabel tag))
    (("M", be 32 root.val) :: if tag = 2 then [("round", be 2 round.val)] else [])

theorem prefixFieldPayload_link (round : SMRound) (root : BindingDigest) :
    prefixFieldPayload 1 round root = roleInput none root := rfl

theorem prefixFieldPayload_pa (round : SMRound) (root : BindingDigest) :
    prefixFieldPayload 2 round root = roleInput (some round) root := rfl

theorem prefixFieldPayload_onCurve (round : SMRound) (root : BindingDigest) :
    prefixFieldPayload 0 round root = frame (deviceDST "on-curve-challenge") (digestFields root) := rfl

private def fieldRoots (key : ByteArray) : List BindingDigest :=
  match readAuthenticationB0 key with
  | none => []
  | some (_, payload) => (List.finRange 3).filterMap fun i =>
      firstFrameDigest (deviceDST (fieldLabel i)) "M" payload

private theorem fieldRoots_has_root (tag : Fin 3) (round : SMRound) (root : BindingDigest) :
    root ∈ fieldRoots (b0Key (prefixFieldPayload tag round root) (deviceFieldDST tag)) := by
  have registered : deviceFieldDST tag ∈ publicXmdTags := by fin_cases tag <;> decide
  have decoded := (readAuthenticationB0_spec _ (deviceFieldDST tag) (prefixFieldPayload tag round root)).mpr
    ⟨registered, rfl⟩
  simp only [fieldRoots, decoded, List.mem_filterMap]
  exact ⟨tag, by simp, firstFrameDigest_frame _ _ _ _⟩

private def fieldAndBbsTags : List ByteArray := bbsTag :: (List.finRange 3).map deviceFieldDST

private def coordinateTargets (limbs reps : Nat) : PrefixHashRead → List BindingDigest
  | .sha key _ =>
    (bindingInnerCandidate key).toList ++ ((readTransfer limbs reps key).map Prod.fst).toList ++
      fieldAndBbsTags.filterMap (fun dst => readFirst dst key) ++ fieldRoots key
  | .shake key _ => (ShakeProjection.readAddress key).toList

/-- The complete set of values a new SHA reply can hit in order to pin a
registered BBS, field, transfer or SHAKE coordinate. The digest window for
an outer binding input works for the parser's actual tail bytes, including
if the tail type was erased by the caller. -/
def prefixCoordinateTargets (limbs reps : Nat) (reads : List PrefixHashRead) : Finset BindingDigest :=
  (reads.flatMap (coordinateTargets limbs reps)).toFinset

private theorem coordinateTargets_length (limbs reps : Nat) (cell : PrefixHashRead) :
    (coordinateTargets limbs reps cell).length ≤ 9 := by
  have optional (p : Option BindingDigest) : p.toList.length ≤ 1 := by cases p <;> simp
  cases cell with
  | shake key _ => exact (optional (ShakeProjection.readAddress key)).trans (by decide)
  | sha key _ =>
    have a := optional (bindingInnerCandidate key)
    have b := optional ((readTransfer limbs reps key).map Prod.fst)
    have c := List.length_filterMap_le (f := fun dst => readFirst dst key) (l := fieldAndBbsTags)
    have width : fieldAndBbsTags.length = 4 := by simp [fieldAndBbsTags]
    have d : (fieldRoots key).length ≤ 3 := by
      unfold fieldRoots
      split
      · simp
      · exact (List.length_filterMap_le ..).trans_eq (by simp)
    simp only [coordinateTargets, List.length_append]
    rw [width] at c
    omega

theorem prefixCoordinateTargets_card (limbs reps : Nat) (reads : List PrefixHashRead) :
    (prefixCoordinateTargets limbs reps reads).card ≤ 9 * reads.length := by
  refine (List.toFinset_card_le _).trans ?_
  induction reads with
  | nil => simp
  | cons cell more ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h := coordinateTargets_length limbs reps cell
    omega

private theorem target_mem {limbs reps : Nat} {reads : List PrefixHashRead} {cell : PrefixHashRead}
    {target : BindingDigest} (h : cell ∈ reads) (decoded : target ∈ coordinateTargets limbs reps cell) :
    target ∈ prefixCoordinateTargets limbs reps reads :=
  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨cell, h, decoded⟩)

private theorem seed_target {limbs reps : Nat} {reads : List PrefixHashRead}
    (dst : ByteArray) (known : dst ∈ fieldAndBbsTags) (seed word : BindingDigest)
    (pin : PrefixHashRead.shaAt (blockKey seed.val 1 dst) reads = some word) :
    seed ∈ prefixCoordinateTargets limbs reps reads := by
  refine target_mem (PrefixHashRead.shaAt_mem pin) ?_
  have h := (readFirst_spec dst (blockKey seed.val 1 dst) seed).mpr rfl
  simp only [coordinateTargets, List.mem_append]
  exact Or.inl (Or.inr (List.mem_filterMap.mpr ⟨dst, known, h⟩))

/-- Follow the selected device root back through the outer and inner
registered reads. The outer address may have been pinned already, but
its embedded inner digest then belongs to the prefix digest targets. -/
theorem deviceRootPrefix_split (limbs reps : Nat) (reads : List PrefixHashRead) (after : Cache)
    (message : ByteArray) (tail : DeviceBindingTailBytes) (inner root : BindingDigest)
    (innerRead : after message = some inner) (outerRead : after (bindingAddress inner tail) = some root)
    (wanted : root ∈ prefixCoordinateTargets limbs reps reads) :
    (∃ d, .sha message d ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixCoordinateTargets limbs reps reads) := by
  cases priorOuter : PrefixHashRead.shaAt (bindingAddress inner tail) reads with
  | none => exact Or.inr ⟨_, root, priorOuter, outerRead, wanted⟩
  | some d =>
    cases priorInner : PrefixHashRead.shaAt message reads with
    | some old => exact Or.inl ⟨old, PrefixHashRead.shaAt_mem priorInner⟩
    | none =>
      refine Or.inr ⟨message, inner, priorInner, innerRead, target_mem (PrefixHashRead.shaAt_mem priorOuter) ?_⟩
      simp [coordinateTargets, bindingInnerCandidate_address]

theorem coordinateShakePin_split (limbs reps : Nat) (reads : List PrefixHashRead) (after : Cache)
    (message : ByteArray) (tail : DeviceBindingTailBytes) (inner root : BindingDigest) (reply : Prefix128)
    (innerRead : after message = some inner) (outerRead : after (bindingAddress inner tail) = some root)
    (pin : PrefixHashRead.shakeRootAt reads root = some reply) :
    (∃ d, .sha message d ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixCoordinateTargets limbs reps reads) :=
  deviceRootPrefix_split limbs reps reads after message tail inner root innerRead outerRead
    (target_mem (PrefixHashRead.shakeAt_mem pin) (by simp [coordinateTargets]))

theorem coordinateTransferPin_split (limbs reps : Nat) (fits : limbs * reps ≤ 65536)
    (reads : List PrefixHashRead) (after : Cache) (message : ByteArray) (tail : DeviceBindingTailBytes)
    (inner root reply : BindingDigest) (j : Fin limbs) (i : Fin reps)
    (innerRead : after message = some inner) (outerRead : after (bindingAddress inner tail) = some root)
    (pin : PrefixHashRead.shaAt (transferAddress root j i) reads = some reply) :
    (∃ d, .sha message d ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixCoordinateTargets limbs reps reads) := by
  refine deviceRootPrefix_split limbs reps reads after message tail inner root innerRead outerRead ?_
  have decoded := (readTransfer_spec fits (transferAddress root j i) root j i).mpr rfl
  exact target_mem (PrefixHashRead.shaAt_mem pin) (by simp [coordinateTargets, decoded])

theorem coordinateFieldPin_split (limbs reps : Nat) (reads : List PrefixHashRead) (after : Cache)
    (message : ByteArray) (tail : DeviceBindingTailBytes) (inner root seed reply : BindingDigest)
    (tag : Fin 3) (round : SMRound)
    (innerRead : after message = some inner) (outerRead : after (bindingAddress inner tail) = some root)
    (seedRead : after (b0Key (prefixFieldPayload tag round root) (deviceFieldDST tag)) = some seed)
    (pin : PrefixHashRead.shaAt (blockKey seed.val 1 (deviceFieldDST tag)) reads = some reply) :
    (∃ d, .sha message d ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixCoordinateTargets limbs reps reads) := by
  let addr := b0Key (prefixFieldPayload tag round root) (deviceFieldDST tag)
  cases priorSeed : PrefixHashRead.shaAt addr reads with
  | none =>
    have known : deviceFieldDST tag ∈ fieldAndBbsTags :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tag, by simp, rfl⟩)
    exact Or.inr ⟨addr, seed, priorSeed, seedRead, seed_target _ known _ _ pin⟩
  | some d =>
    refine deviceRootPrefix_split limbs reps reads after message tail inner root innerRead outerRead ?_
    exact target_mem (PrefixHashRead.shaAt_mem priorSeed)
      (List.mem_append_right _ (fieldRoots_has_root tag round root))

theorem coordinateBbsPin_split (limbs reps : Nat) (reads : List PrefixHashRead) (after : Cache)
    (payload : ByteArray) (seed reply : BindingDigest)
    (seedRead : after (b0Key payload bbsTag) = some seed)
    (pin : PrefixHashRead.bbsFirstAt reads seed = some reply) :
    (∃ d, .sha (b0Key payload bbsTag) d ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixCoordinateTargets limbs reps reads) := by
  cases prior : PrefixHashRead.shaAt (b0Key payload bbsTag) reads with
  | some d => exact Or.inl ⟨d, PrefixHashRead.shaAt_mem prior⟩
  | none => exact Or.inr ⟨_, seed, prior, seedRead, seed_target bbsTag (by simp [fieldAndBbsTags]) _ _ pin⟩

end DeviceBinding.AnonymousEnrollment
