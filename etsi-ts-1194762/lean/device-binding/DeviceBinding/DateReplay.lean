-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDateWallet
import DeviceBinding.PSDateTable

/-! # Repeating the actual two verifier reads in the wallet table

Both applications use one table for the two slots. A rejected wallet
returns its entire post-attempt table and has no packet to verify.
A successful wallet is verified using the lazy oracle at the two
recomputed addresses, without trusting the packet's claimed replies.
The resulting decision and final table are deterministic on support,
including when either or both replies were already cached. -/

namespace DeviceBinding.DateComparison
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {S P F : Fin 2 → Type} {H Out : Type} [DecidableEq H]
  (V : StarSetting 2 S P F H FieldWord (BbsDate.Decorated Out))

abbrev Result (H Out : Type) := Option (BbsDate.Decorated Out) × Cache H FieldWord

def replay (z : Result H Out) : ProbComp (Option Bool × Cache H FieldWord) :=
  match z.1 with
  | none => pure (none,z.2)
  | some o => do
    let a ← (roStep (V.hashOf 0 o)).run z.2
    let b ← (roStep (V.hashOf 1 o)).run a.2
    pure (some (V.accepts o (PSDate.Config.words a.1 b.1)),b.2)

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
    have both : PSDate.Config.words (o.2 0) (o.2 1) = o.2 := by
      funext i
      fin_cases i <;> rfl
    simp only [replay,ho,Option.map_some,Derived.roStep_run_cached _ _ (cells 0),
      pure_bind,Derived.roStep_run_cached _ _ (cells 1),both,ok]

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

variable {L N D U : ℕ} {Msg GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

section Bbs
variable [DecidableEq GT] {C : BbsDate.Config L N Msg} (p : C.Single U)
  (w : Witness BLSScalar BlsG1 U N)
local notation "B" => BbsDate.setting (C.ports e) C.check

theorem bbs_replay (reg : ∀ v, (p.install v).Registered)
    {x : BLSScalar} (ok : p.Eligible w x)
    (σ : Cache BbsDate.Addresses FieldWord) {z : Result BbsDate.Addresses (BbsDate.Packet L N Msg)}
    (hz : z ∈ support (p.wallet w σ)) :
    Stable B σ z := by
  obtain ⟨old,verify⟩ := p.wallet_ok w e reg x ok σ hz
  refine replay_of_cells B σ z old ?_
  intro o h
  obtain ⟨o',h',a,b⟩ := verify (by rw [h]; simp)
  cases Option.some.inj (h'.symm.trans h)
  exact ⟨a,b⟩

theorem bbs_decision (reg : ∀ v, (p.install v).Registered)
    {x : BLSScalar} (ok : p.Eligible w x) :
    Pr{let z ← recorded B (p.wallet w (fun _ => none))}[z.2.1 ≠ some true] ≤
      BbsDate.Config.Single.allowance U N :=
  (failure_eq B _ _ (fun _ h => bbs_replay e p w reg ok (fun _ => none) h)).trans_le
    (p.abort_bound w x ok)

end Bbs

section Ps
variable [DecidableEq (PSDate.Address GT L N D)]
  (C : PSDate.Config L N D Msg)
  (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
  (w : PSDate.Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)

theorem ps_replay (ok : C.Valid w e) (σ : PSDate.Config.Table GT L N D)
    {z : PSDate.Config.View GT L N D Msg × PSDate.Config.Table GT L N D}
    (hz : z ∈ support (C.twoRead e cyclic w nonce digest σ)) :
    Stable (C.setting e) σ (some z.1.1,z.2) := by
  obtain ⟨ac,cells,old,_⟩ := C.table_support e cyclic w nonce digest ok σ hz
  refine replay_of_cells (C.setting e) σ _ old (fun o h => ?_)
  cases Option.some.inj h
  refine ⟨ac,fun i => ?_⟩
  exact (congrArg z.2 (cells i).1).trans (cells i).2

noncomputable def psWallet (σ : PSDate.Config.Table GT L N D) :=
  (fun z => (some z.1.1,z.2)) <$> C.twoRead e cyclic w nonce digest σ

theorem ps_decision (ok : C.Valid w e) (σ : PSDate.Config.Table GT L N D) :
    Pr{let z ← recorded (C.setting e) (psWallet e C cyclic w nonce digest σ)}[
      z.2.1 ≠ some true] = 0 := by
  have stable : ∀ z ∈ support (psWallet e C cyclic w nonce digest σ), Stable (C.setting e) σ z := by
    intro z hz
    rw [psWallet,support_map] at hz
    obtain ⟨out,hout,rfl⟩ := hz
    exact ps_replay e C cyclic w nonce digest ok σ hout
  rw [failure_eq _ σ _ stable,psWallet,prEvent_map]
  exact prEvent_eq_zero_of_forall_not _ _ (fun _ h => nomatch h)

end Ps

end DeviceBinding.DateComparison
