-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TriplePreparation
import DeviceBinding.PSDatePmBoundState
import DeviceBinding.PSDatePmComparison

/-! # Repeating the actual three verifier reads in the wallet table

Both applications use one table for the three slots. A rejected wallet
returns its entire post-attempt table and has no packet to verify.
A successful wallet is verified using the lazy oracle at the three
recomputed addresses, without trusting the packet's claimed replies.
The resulting decision and final table are deterministic on support,
including when all three replies were already cached. -/

namespace DeviceBinding.TripleReplay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {S P F : Fin 3 → Type} {H Out : Type} [DecidableEq H]
  (V : StarSetting 3 S P F H FieldWord (BbsDatePm.Decorated Out))

abbrev Result (H Out : Type) := Option (BbsDatePm.Decorated Out) × Cache H FieldWord

def replay (z : Result H Out) : ProbComp (Option Bool × Cache H FieldWord) :=
  match z.1 with
  | none => pure (none,z.2)
  | some o => do
    let a ← (roStep (V.hashOf 0 o)).run z.2
    let b ← (roStep (V.hashOf 1 o)).run a.2
    let c ← (roStep (V.hashOf 2 o)).run b.2
    pure (some (V.accepts o (BbsDatePm.Config.words a.1 b.1 c.1)),c.2)

def Stable (σ : Cache H FieldWord) (z : Result H Out) : Prop :=
  (∀ j a, σ j = some a → z.2 j = some a) ∧
  replay V z = pure (z.1.map (fun _ => true),z.2)

theorem replay_of_cells (σ : Cache H FieldWord) (z : Result H Out)
    (old : ∀ j a, σ j = some a → z.2 j = some a)
    (present : ∀ o, z.1 = some o →
      V.accepts o o.2 = true ∧ ∀ i, z.2 (V.hashOf i o) = some (o.2 i)) :
    Stable V σ z := by
  refine ⟨old,?_⟩
  cases ho : z.1 with
  | none => simp only [replay,ho,Option.map_none]
  | some o =>
    obtain ⟨ok,cells⟩ := present o ho
    have all : BbsDatePm.Config.words (o.2 0) (o.2 1) (o.2 2) = o.2 := by
      funext i
      fin_cases i <;> rfl
    simp only [replay,ho,Option.map_some,Derived.roStep_run_cached _ _ (cells 0),
      pure_bind,Derived.roStep_run_cached _ _ (cells 1),Derived.roStep_run_cached _ _ (cells 2),all,ok]

/-- Retain the entire original along with the actual decisions and
completion cache. This is an exact program identity on honest support. -/
def recorded (W : ProbComp (Result H Out)) :
    ProbComp (Result H Out × Option Bool × Cache H FieldWord) := do
  let z ← W
  let answer ← replay V z
  pure (z,answer)

theorem recorded_law (σ : Cache H FieldWord) (W : ProbComp (Result H Out))
    (ok : ∀ z ∈ support W, Stable V σ z) :
    recorded V W = (fun z => (z,z.1.map (fun _ => true),z.2)) <$> W := by
  rw [recorded,map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rw [(ok z hz).2,pure_bind]
  rfl

theorem failure_eq (σ : Cache H FieldWord) (W : ProbComp (Result H Out))
    (ok : ∀ z ∈ support W, Stable V σ z) :
    Pr{let z ← recorded V W}[z.2.1 ≠ some true] = Pr{let z ← W}[z.1 = none] := by
  rw [recorded_law V σ W ok,prEvent_map]
  apply prEvent_congr
  intro z
  cases z.1 <;> simp

variable {L N D U k : ℕ} {Msg GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

section Bbs
open BbsDatePm.Config (cache State)
variable [DecidableEq GT] (C : BbsDatePm.Config L N k Msg) (p : C.toConfig.Single U)
  (w : Witness BLSScalar BlsG1 U N)
  (d : BbsDate.Config.Single.Recipe N) (count : 1 ≤ k) (direct : Bool)
  (reg : ∀ v, (p.install v).Registered) (x : BLSScalar)
  (ok : p.Eligible w x) (seed : C.ValidSeed p w) (τ : State)
local notation "B" => BbsDatePm.setting (C.ports e) C.check

noncomputable def bbs :=
  (fun z => (z.1,cache z.2)) <$> C.rebuilt p w d count direct τ

include reg ok seed

theorem bbs_replay {z : Result BbsDatePm.Addresses (BbsDatePm.Packet L N k Msg)}
    (hz : z ∈ support (bbs C p w d count direct τ)) :
    Stable B (cache τ) z := by
  rw [bbs,support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  rw [C.splitPrepared] at hv
  simp only [mem_support_bind_iff] at hv
  obtain ⟨u,hu,m,_,hz⟩ := hv
  obtain ⟨old,_,verify⟩ := C.verifyPrepared p w d e reg x ok seed τ hu m hz
  refine replay_of_cells B (cache τ) _ old ?_
  intro o h
  obtain ⟨o',h',a,b⟩ := verify (by change v.1 = some o at h; rw [h]; simp)
  cases Option.some.inj (h'.symm.trans h)
  exact ⟨a,b⟩

theorem bbs_bound (prior : Finset BbsDate.Addresses)
    (cover : DateComparison.CoreCover p τ.1 prior) :
    Pr{let z ← recorded B (bbs C p w d count direct τ)}[z.2.1 ≠ some true] ≤
      (prior.card : ℝ≥0∞) / blsOrder + BbsDate.Config.Single.allowance U N +
        Pr{let m ← C.sampler count direct}[C.keep m ≠ true] := by
  rw [failure_eq B (cache τ) _ (fun _ hz =>
    bbs_replay e C p w d count direct reg x ok seed τ hz),bbs,prEvent_map]
  refine (prEvent_mono _ _ (fun z => ¬ C.Verified e z) ?_).trans
    (C.preparedBound p w d count direct e reg x ok seed τ prior cover)
  rintro z h ⟨o,good,_⟩
  exact Option.some_ne_none _ (good.symm.trans h)

end Bbs

section Ps
variable [DecidableEq (PSDatePm.Address GT L N D)] (C : PSDatePm.Config L N D k Msg)
  (w : PSDate.Holder L Msg) (nonce : PluginNonce) (d : (Fin N → BlsG1) → BindingDigest)
  (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
  (τ : PSDatePm.Config.Table GT L N D)
  (ok : C.Valid e w)

noncomputable def ps :=
  (fun z => (z.1.map Prod.fst,z.2)) <$> C.boundRead e w nonce d cyclic τ

include ok

theorem ps_replay {z : Result (PSDatePm.Address GT L N D) (PSDatePm.Packet L N D k Msg)}
    (hz : z ∈ support (ps e C w nonce d cyclic τ)) :
    Stable (C.setting e) τ z := by
  rw [ps,support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨_,⟨old,_,ver⟩,_⟩ := C.bound_real_ok e w nonce d cyclic τ ok hv
  refine replay_of_cells (C.setting e) τ _ old ?_
  intro o h
  change v.1.map Prod.fst = some o at h
  cases ho : v.1 with
  | none => rw [ho] at h; cases h
  | some a =>
    rw [ho] at h ver
    cases Option.some.inj h
    exact ⟨ver.1,fun i => (congrArg v.2 (ver.2.1 i).1).trans (ver.2.1 i).2⟩

theorem ps_exact :
    Pr{let z ← recorded (C.setting e) (ps e C w nonce d cyclic τ)}[z.2.1 ≠ some true] =
      (blsOrder : ℝ≥0∞)⁻¹ := by
  rw [failure_eq (C.setting e) τ _ (fun _ hz => ps_replay e C w nonce d cyclic τ ok hz),
    ps,prEvent_map,← C.failure_exact e w nonce 0 cyclic τ ok]
  let g := fun t : C.Tape => C.keep t.mask ≠ true
  have E : (fun z => z.1.map Prod.fst = none) <$> C.boundRead e w nonce d cyclic τ =ᵈ
      g <$> C.tapes := by
    rw [PSDatePm.Config.boundRead,PSDatePm.Config.readVarying,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    exact PSDatePm.Config.constant_on _ _ _ (fun z hz =>
      propext (by simpa only [Option.map_eq_none_iff] using
        (C.read_support e w nonce _ cyclic ok τ t hz).1))
  have F : (fun z => ¬C.Success e z) <$> C.threeRead e w nonce 0 cyclic τ =ᵈ g <$> C.tapes := by
    rw [PSDatePm.Config.threeRead,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    exact PSDatePm.Config.constant_on _ _ _ (fun z hz =>
      propext (not_congr (C.succeeds_iff e w nonce 0 cyclic τ ok t hz)))
  simpa only [prEvent_map,id] using (E.trans F.symm).prEvent_eq id

end Ps

end DeviceBinding.TripleReplay
