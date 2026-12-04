-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryXmdFirstBlock
import DeviceBinding.AuxiliaryTransferRaw
import DeviceBinding.SharedShaDirectReader

/-! Exact partition of public SHA bytes for a single XMD first-block domain.
Every caller sees the same first-block value, even through raw byte queries. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryXmd
open SharedShaXmd

def readFirst (dst key : ByteArray) : Option BindingDigest :=
  let d := digestFromBE ⟨(key.data.toList.take 32).toArray⟩
  if key = blockKey d.val 1 dst then some d else none

private theorem keyPrefix (d : BindingDigest) (dst : ByteArray) :
    (blockKey d.val 1 dst).data.toList.take 32 = (be 32 d.val).data.toList := by
  change (((be 32 d.val).push 1 ++ dstPrime dst).data.toList.take 32) = _
  simp only [ByteArray.data_append, ByteArray.push, Array.toList_append, Array.toList_push, List.append_assoc]
  have width : (be 32 d.val).data.toList.length = 32 := be_size 32 d.val
  exact List.take_left' width

theorem readFirst_spec (dst key : ByteArray) (d : BindingDigest) :
    readFirst dst key = some d ↔ key = blockKey d.val 1 dst := by
  constructor
  · intro h
    dsimp only [readFirst] at h
    split at h
    next hit => exact Option.some.inj h ▸ hit
    next => cases h
  · rintro rfl
    have bytes : (⟨((blockKey d.val 1 dst).data.toList.take 32).toArray⟩ : ByteArray) = be 32 d.val := by
      rw [keyPrefix]
    simp [readFirst, bytes, digestFromBE_be]

def joinFirst (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (words : BindingDigest → BindingDigest) (k : ByteArray) :=
  match readFirst dst k with
  | none => outside k
  | some d => words d

theorem join_update (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (words : BindingDigest → BindingDigest) (d w : BindingDigest) :
    joinFirst outside dst (Function.update words d w) =
      Function.update (joinFirst outside dst words) (blockKey d.val 1 dst) w := by
  funext k
  by_cases eq : k = blockKey d.val 1 dst
  · subst k
    simp [joinFirst,(readFirst_spec dst _ d).mpr rfl]
  · rw [Function.update_of_ne eq]
    unfold joinFirst
    split
    · rfl
    · rename_i e parsed
      have ne : e ≠ d := fun h => eq ((readFirst_spec dst k d).mp (h ▸ parsed))
      exact Function.update_of_ne ne ..

private theorem outsideFirst (outside : ByteArray → BindingDigest) (dst key : ByteArray)
    (words : BindingDigest → BindingDigest) (miss : ∀ d : BindingDigest, key ≠ blockKey d.val 1 dst) :
    joinFirst outside dst words key = outside key := by
  cases h : readFirst dst key with
  | none => simp [joinFirst,h]
  | some d => exact (miss d ((readFirst_spec dst _ _).mp h)).elim

/-- At fixed input, the XMD output on the joined table has one variable first
block and a dependent suffix determined entirely by the outside function. -/
theorem joined_expand (outside : ByteArray → BindingDigest) (msg dst : ByteArray)
    (words : BindingDigest → BindingDigest) :
    let seed := outside (b0Key msg dst)
    let w := words seed
    fixedExpand (joinFirst outside dst words) msg dst =
      output w (outside (blockKey (seed.val ^^^ w.val) 2 dst)) := by
  intro seed w
  have b0 := outsideFirst outside dst (b0Key msg dst) words (fun d => b0Key_ne_blockKey msg dst d.val 1)
  have b1 : joinFirst outside dst words (blockKey seed.val 1 dst) = w := by
    simp [joinFirst, (readFirst_spec dst _ seed).mpr rfl, w]
  have b2 := outsideFirst outside dst (blockKey (seed.val ^^^ w.val) 2 dst) words
    (fun d => (blockKeys_round_ne d.val _ _ _).symm)
  unfold fixedExpand
  dsimp only
  rw [b0, b1, b2]

open OracleSpec OracleComp ShakeFork.Counting
abbrev SeedTable := BindingDigest → BindingDigest
abbrev SeedOracle := BindingDigest →ₒ BindingDigest

def routeFirst (outside : ByteArray → BindingDigest) (dst : ByteArray) :
    QueryImpl AuxiliaryTransfer.RawSHA (OracleComp SeedOracle) := fun key =>
  match readFirst dst key with
  | none => pure (outside key)
  | some d => SeedOracle.query d

private theorem route_exact {A : Type} (P : OracleComp AuxiliaryTransfer.RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (words : SeedTable) :
    AuxiliaryTransfer.run (simulateQ (routeFirst outside dst) P) words =
      AuxiliaryTransfer.run P (joinFirst outside dst words) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key next ih =>
    simp only [AuxiliaryTransfer.run, simulateQ_bind, simulateQ_spec_query]
    unfold routeFirst joinFirst
    split <;> simp <;> exact ih _

private theorem route_budget {A : Type} (P : OracleComp AuxiliaryTransfer.RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (routeFirst outside dst) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind key next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind, simulateQ_spec_query, routeFirst]
    split
    · simp only [pure_bind]
      exact (ih _ _ (budget.2 _)).mono (by simp)
    · rw [isQueryBoundP_query_bind_iff]
      exact ⟨budget.1,fun w => ih w _ (budget.2 _)⟩

private theorem score_read {A : Type} (P : OracleComp SeedOracle A) (pick : A → BindingDigest)
    (words : SeedTable) : pick (AuxiliaryTransfer.run P words) ∈ visitSet
      (P >>= fun a => SeedOracle.query (pick a)) words := by
  induction P using OracleComp.inductionOn with
  | pure _ => exact Finset.mem_insert_self ..
  | query_bind d next ih =>
    rw [bind_assoc]
    exact Finset.mem_insert_of_mem (ih (words d))

/-- The scored raw program and XMD share every primitive byte answer. A
usable partner scores at the same seed with a different actual field value.
Here the message used by each pass may depend on that pass's output. -/
theorem raw_few_partners {A : Type} (P : OracleComp AuxiliaryTransfer.RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (score : A → Bool)
    (msg : A → ByteArray) (q h : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    let out := fun b : SeedTable => AuxiliaryTransfer.run P (joinFirst outside dst b)
    let acc := Finset.univ.filter fun b => score (out b) = true
    let pick := fun b => outside (b0Key (msg (out b)) dst)
    let field := fun b w => fieldChallenge (toFieldWord (output w (outside (blockKey ((pick b).val ^^^ w.val) 2 dst))))
    let rare := acc.filter fun c => (usable acc pick (fun x w => field x w ≠ field x (x (pick x))) c).card ≤ h
    Fintype.card BindingDigest * rare.card ≤ Fintype.card SeedTable * (q+1) * (fieldFiberBound+h) := by
  intro out acc pick field rare
  let client := simulateQ (routeFirst outside dst) P
  let key := fun a => outside (b0Key (msg a) dst)
  let witness := client >>= fun a => SeedOracle.query (key a)
  have spent : IsQueryBoundP witness (fun _ => True) (q+1) :=
    isQueryBoundP_bind (route_budget P outside dst q budget) fun a _ => by
      rw [isQueryBoundP_iff_isChargeBound]
      change PFunctor.FreeM.IsChargeBound (liftM (SeedOracle.query (key a))) _ 1
      rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
      decide
  have reached (b : SeedTable) (_ : b ∈ acc) : pick b ∈ visitSet witness b := by
    change key (AuxiliaryTransfer.run P (joinFirst outside dst b)) ∈ visitSet witness b
    rw [← route_exact P outside dst b]
    exact score_read client key b
  exact first_block_rare witness (q+1) spent acc pick reached
    (fun c w => outside (blockKey ((pick c).val ^^^ w.val) 2 dst)) h

end DeviceBinding.SharedShaReplay.AuxiliaryXmd
