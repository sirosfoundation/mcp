-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryReplayAvailability
import DeviceBinding.SharedShaDirectReader

/-! Lift the transfer-partner bound to a raw, adaptively queried SHA program.
Only answers at canonical transfer byte addresses are collected into blocks.
All callers see the same digest at the same bytes. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryTransfer
open OracleComp OracleSpec ShakeFork.Counting
abbrev Site (limbs : Nat) := BindingDigest × Fin limbs
abbrev Blocks (limbs reps : Nat) := Site limbs → TransferBlock reps
abbrev BlockSpec (limbs reps : Nat) := Site limbs →ₒ TransferBlock reps
abbrev RawSHA := ByteArray →ₒ BindingDigest

def joined {limbs reps : Nat} (outside : ByteArray → BindingDigest) (blocks : Blocks limbs reps)
    (bytes : ByteArray) : BindingDigest :=
  match readTransfer limbs reps bytes with
  | none => outside bytes
  | some (d,j,t) => blocks (d,j) t

theorem joined_transfer {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (blocks : Blocks limbs reps) (d : BindingDigest) (j : Fin limbs)
    (t : Fin reps) : joined outside blocks (transferAddress d j t) = blocks (d,j) t := by
  simp [joined, (readTransfer_spec fits _ d j t).mpr rfl]

/-- Every byte outside this one vector of canonical addresses retains its old
answer, including any public queries issued by the client before verification. -/
theorem update_other {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (blocks : Blocks limbs reps) (d : BindingDigest) (j : Fin limbs)
    (word : TransferBlock reps) (bytes : ByteArray) (other : ∀ t : Fin reps, bytes ≠ transferAddress d j t) :
    joined outside (Function.update blocks (d,j) word) bytes = joined outside blocks bytes := by
  cases h : readTransfer limbs reps bytes with
  | none => simp [joined, h]
  | some site =>
    obtain ⟨root, limb, rep⟩ := site
    have ne : (root,limb) ≠ (d,j) := by
      intro eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact other rep ((readTransfer_spec fits bytes _ _ _).mp h)
    simp [joined, h, Function.update_of_ne ne]

def route (limbs reps : Nat) (outside : ByteArray → BindingDigest) :
    QueryImpl RawSHA (OracleComp (BlockSpec limbs reps)) := fun bytes =>
  match readTransfer limbs reps bytes with
  | none => pure (outside bytes)
  | some (d,j,t) => (fun b => b t) <$> (BlockSpec limbs reps).query (d,j)

def run {K W A : Type} (P : OracleComp (K →ₒ W) A) (fn : K → W) : A :=
  simulateQ (r := Id) (fun k => pure (fn k)) P

theorem route_exact {limbs reps : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (blocks : Blocks limbs reps) (P : OracleComp RawSHA A) :
    run (simulateQ (route limbs reps outside) P) blocks = run P (joined outside blocks) := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind bytes next ih =>
    simp only [run, simulateQ_bind, simulateQ_spec_query]
    unfold route joined
    split <;> simp [simulateQ_map] <;> exact ih _

theorem route_budget {limbs reps q : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (P : OracleComp RawSHA A) (bounded : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (route limbs reps outside) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure a => simp
  | query_bind bytes next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have pos : 0 < q := bounded.1.resolve_left (by simp)
    simp only [simulateQ_bind, simulateQ_spec_query, route]
    split
    · simp only [pure_bind]
      exact (ih _ (bounded.2 _)).mono (by simp)
    · rw [bind_map_left, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr pos, fun w => ih _ (bounded.2 _)⟩

private theorem score_read {limbs reps : Nat} {A : Type} (P : OracleComp (BlockSpec limbs reps) A)
    (pick : A → Site limbs) (blocks : Blocks limbs reps) :
    pick (run P blocks) ∈ visitSet (P >>= fun a => (BlockSpec limbs reps).query (pick a)) blocks := by
  induction P using OracleComp.inductionOn with
  | pure a => exact Finset.mem_insert_self ..
  | query_bind site next ih =>
    rw [bind_assoc]
    exact Finset.mem_insert_of_mem (ih (blocks site))

/-- The scored raw program may use any bytes and choose the transfer site
after all its queries. Each alternate run must score and choose the same
site. One final observation query pays for that choice even if the raw
program did not ask for it. -/
theorem raw_few_partners {limbs reps bits q : Nat} (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) {A : Type} (P : OracleComp RawSHA A)
    (score : A → Bool) (site : A → Site limbs) (h : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    let output := fun b : Blocks limbs reps => run P (joined outside b)
    let acc := Finset.univ.filter fun b => score (output b) = true
    let pick := fun b => site (output b)
    let different := fun (c : Blocks limbs reps) w => limbChallenge bits fits w ≠ limbChallenge bits fits (c (pick c))
    let rare := acc.filter fun c => (usable acc pick different c).card ≤ h
    Fintype.card (TransferBlock reps) * rare.card ≤
      Fintype.card (Blocks limbs reps) * (q+1) * ((2 ^ (256-bits)) ^ reps + h) := by
  let client := simulateQ (route limbs reps outside) P
  let observe := client >>= fun a => (BlockSpec limbs reps).query (site a)
  have spent : IsQueryBoundP observe (fun _ => True) (q+1) :=
    isQueryBoundP_bind (route_budget outside P budget) fun a _ => by
      rw [isQueryBoundP_iff_isChargeBound]
      change PFunctor.FreeM.IsChargeBound (liftM ((BlockSpec limbs reps).query (site a))) _ 1
      rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
      decide
  let output := fun b : Blocks limbs reps => run P (joined outside b)
  let pick := fun b => site (output b)
  let acc := Finset.univ.filter fun b => score (output b) = true
  have selected (b) (_ : b ∈ acc) : pick b ∈ visitSet observe b := by
    change site (run P (joined outside b)) ∈ visitSet observe b
    rw [← route_exact outside b P]
    exact score_read client site b
  exact projected_auxiliary_centers observe (q+1) spent (fun _ => 0) acc pick selected
    (fun _ => limbChallenge bits fits) _ h (fun c _ => limbChallenge_fiber fits (c (pick c)))

end DeviceBinding.SharedShaReplay.AuxiliaryTransfer
