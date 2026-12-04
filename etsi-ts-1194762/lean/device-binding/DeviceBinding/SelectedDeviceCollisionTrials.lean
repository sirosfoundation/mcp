-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DeviceTrialCollision

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

/-- Each address pair which could be selected by the device schedule. The extra alternative
in each list covers the actual fallback used when all its trials miss. -/
abbrev DeviceTrialIndex (limbs T U : Nat) (R : Type) :=
  Bool ⊕ ((Fin limbs × Option (Fin T) × Bool) ⊕ (Option R × Option (Fin U) × Fin 3))

private def anchorSite (outer : Bool) : DeviceHashSite := if outer then .outer else .inner

def indexedDeviceTrial {limbs reps T U : Nat} {R : Type} (rounds : R → SMRound) (xs : SearchCoins reps T U) :
    DeviceTrialIndex limbs T U R → TrialRole limbs reps × DeviceHashSite
  | .inl b => (.physical,anchorSite b)
  | .inr (.inl (j,n,b)) => (.transfer j ((n.map xs.1).getD (fun _ => 0)),anchorSite b)
  | .inr (.inr (i,n,site)) =>
      (.field (i.map rounds) ((n.map xs.2).getD 0),
        if site = 0 then .inner else if site = 1 then .outer else .fieldSeed (i.map rounds))

private theorem first_or_fallback {A : Type} {n : Nat} (test : A → Bool) (xs : Fin n → A) (v : A) :
    ∃ i : Option (Fin n), ((i.map xs).getD v) = (firstPassing test xs).getD v := by
  cases h : firstPassing test xs with
  | none => exact ⟨none,rfl⟩
  | some a =>
    have mem : a ∈ List.ofFn xs := List.mem_of_find?_eq_some h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp mem
    exact ⟨some j,hj⟩

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def trialCollisionAt {R : Type} {T U : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs cfg.reps → PhysicalReport Obs Obs) (w : World limbs cfg.reps)
    (parsed : ParsedBindingTail pg v) (rounds : R → SMRound) (xs : SearchCoins cfg.reps T U)
    (i : DeviceTrialIndex limbs T U R) : Prop :=
  let (role,site) := indexedDeviceTrial rounds xs i
  let pair := trialViewsAt outside F w (·.binding) role
  let addr := siteAt pg v (sha outside w) parsed site
  collideAt (sha outside w) (addr pair.1) (addr pair.2)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem selectedCollision_in_trials {R : Type} {T U bits : Nat} (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v) (rounds : R → SMRound)
    (score : Obs × SigningLog → Bool) (rec : SearchRecord Obs limbs cfg.reps T U) :
    selectedCollision pg v rounds (sha outside rec.2.1.2) parsed
      (selectedViews fits outside rounds score (·.binding) rec) →
      ∃ i, trialCollisionAt pg v outside rec.2.1.1 rec.2.1.2 parsed rounds rec.2.2 i := by
  let F := rec.2.1.1
  let w := rec.2.1.2
  let xs := rec.2.2
  let sc := fun p : PhysicalReport Obs Obs => score p.1.1
  let root := fun p : PhysicalReport Obs Obs => p.1.1.1.binding
  let picks := indexedDeviceTrial (limbs := limbs) rounds xs
  have found (idx : DeviceTrialIndex limbs T U R) (role : TrialRole limbs cfg.reps) (site : DeviceHashSite)
      (chosen : picks idx = (role,site))
      (collision : let pair := trialViewsAt outside F w (·.binding) role
                   let key := siteAt pg v (sha outside w) parsed site
                   collideAt (sha outside w) (key pair.1) (key pair.2)) :
      ∃ i, trialCollisionAt pg v outside F w parsed rounds xs i := by
    refine ⟨idx,?_⟩
    unfold trialCollisionAt
    rw [show indexedDeviceTrial rounds xs idx = _ from chosen]
    exact collision
  rintro (ha | ⟨j,hj⟩ | ⟨i,hi⟩)
  · rcases ha with h | h
    · exact ⟨.inl false,h⟩
    · exact ⟨.inl true,h⟩
  · obtain ⟨n,hn⟩ := first_or_fallback (transferTest fits F sc root w j) xs.1 (fun _ => 0)
    change (n.map xs.1).getD (fun _ => 0) = transferPick fits F sc root w xs j at hn
    let role := TrialRole.transfer j (transferPick fits F sc root w xs j)
    have chosen (b : Bool) : picks (.inr (.inl (j,n,b))) = (role,anchorSite b) := by
      change ((TrialRole.transfer j ((n.map xs.1).getD _)),anchorSite b) = _
      rw [hn]
    rcases hj with h | h
    · exact found _ role _ (chosen false) h
    · exact found _ role _ (chosen true) h
  · obtain ⟨n,hn⟩ := first_or_fallback (roleTest outside F sc root w (i.map rounds)) xs.2 0
    change (n.map xs.2).getD 0 = fieldPick outside rounds F sc root w xs i at hn
    let role : TrialRole limbs cfg.reps := .field (i.map rounds) (fieldPick outside rounds F sc root w xs i)
    have chosen (j : Fin 3) : picks (.inr (.inr (i,n,j))) =
        (role, if j = 0 then .inner else if j = 1 then .outer else .fieldSeed (i.map rounds)) := by
      change ((TrialRole.field (i.map rounds) ((n.map xs.2).getD 0)),_) = _
      rw [hn]
    rcases hi with (h | h) | h
    · exact found _ role _ (chosen 0) h
    · exact found _ role _ (chosen 1) h
    · exact found _ role _ (chosen 2) h

/-- Explicit count for the union bound. The physical partner is checked at two sites, each
transfer partner at two, and each link or point-addition partner at three. -/
theorem deviceTrialIndex_card (limbs T U : Nat) (R : Type) [Fintype R] :
    Fintype.card (DeviceTrialIndex limbs T U R) =
      2 + limbs*(T+1)*2 + (Fintype.card R+1)*(U+1)*3 := by
  simp [DeviceTrialIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]
  ring

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
