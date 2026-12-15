-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateHit

/-! # Public simulation after observable prior reads

Real presentations always use the table, including on hits. The public
simulator leaves every prior cell intact and emits an explicit stop on
a hit. Erasing just the presentation at the first possible disagreement
is an exact law. It proves a single charge even in a two-holder comparison. -/

namespace DeviceBinding.PSDate.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)

local notation "Cache₂" => Table GT L N D
local notation "Transcript" => View GT L N D Msg
local notation "Addr" => Address GT L N D

abbrev Result (GT : Type) (L N D : ℕ) (Msg : Type) :=
  Option (View GT L N D Msg) × Table GT L N D

local notation "Output" => Result GT L N D Msg

def clash (start : Cache₂) (z : Output) : Prop :=
  match z.1 with
  | none => True
  | some v => Touched start v.2

instance decTouched (start : Cache₂) (q : Fin 2 → Addr) : Decidable (Touched start q) := by
  unfold Touched
  infer_instance

instance decClash (start : Cache₂) (z : Output) : Decidable (clash start z) := by
  unfold clash
  cases z.1 <;> simp only <;> infer_instance

def redact (start : Cache₂) (z : Output) : Output :=
  if clash start z then (none,start) else z

theorem redact_idem (start : Cache₂) (z : Output) :
    redact start (redact start z) = redact start z := by
  unfold redact

  split
  · exact ite_self _
  · rfl

theorem redact_law (start : Cache₂) {X Y : ProbComp Output}
    (eq : redact start <$> X =ᵈ redact start <$> Y) :
    Pr{let z ← X}[clash start z] = Pr{let z ← Y}[clash start z] ∧
    ∀ p : Output → Prop, Pr{let z ← X}[p z ∧ ¬ clash start z] =
      Pr{let z ← Y}[p z ∧ ¬ clash start z] := by
  have hit (z : Output) : clash start (redact start z) ↔ clash start z := by
    unfold redact
    split <;> rename_i h
    · exact iff_of_true trivial h
    · exact Iff.rfl
  constructor
  · have hh := eq.prEvent_eq (clash start)
    simpa only [prEvent_map,hit] using hh
  intro p
  have hg (z : Output) :
      p (redact start z) ∧ ¬ clash start (redact start z) ↔ p z ∧ ¬ clash start z := by
    rw [hit]
    by_cases h : clash start z <;> simp [h,redact]
  simpa only [prEvent_map,hg] using eq.prEvent_eq (fun z => p z ∧ ¬ clash start z)

theorem redact_tv (start : Cache₂) {X Y : ProbComp Output}
    (eq : redact start <$> X =ᵈ redact start <$> Y) {ε : ℝ≥0∞}
    (bad : Pr{let z ← X}[clash start z] ≤ ε) :
    letI : MeasurableSpace Output := ⊤
    measureETVDist X Y ≤ ε := by
  let : MeasurableSpace Output := ⊤
  obtain ⟨prob,agree⟩ := redact_law start eq
  have h := tv_split X Y Y Y (clash start) ε agree (fun _ => rfl) bad (prob.symm.trans_le bad)
  simpa only [measureETVDist_self,zero_add] using h

def release (z : Transcript × Cache₂) : Output := (some z.1,z.2)

variable [DecidableEq (Address GT L N D)]

def insertFresh (start : Cache₂) (v : Transcript) : Output :=
  redact start (some v,store start v)

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)

local notation "Q" => C.queries w nonce digest

variable (base : BlsG1) (start : Table GT L N D)

noncomputable def after : ProbComp Output :=
  release <$> C.twoRead e cyclic w nonce digest start

noncomputable def simulateAfter (p : Public L D Msg) : ProbComp Output :=
  insertFresh start <$> C.simulator p e cyclic base

theorem redacted_real :
    redact start <$> C.after e cyclic w nonce digest start =ᵈ
      insertFresh start <$> C.play e cyclic w nonce digest := by
  simp only [after,twoRead,play,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun t => ?_
  by_cases h : Touched start (Q t e cyclic)
  · have cleared (a b) : insertFresh start (C.answer w nonce digest t cyclic (words a b),
        Q t e cyclic) = (none,start) := ite_eq_left h
    have H (a b) (u : Cache₂) : redact start (release
        ((C.answer w nonce digest t cyclic (words a b),Q t e cyclic),u)) = (none,start) := ite_eq_left h
    simp only [cleared,readPacket,map_bind,map_pure,H]
    refine EvalDistEq.trans ?_ ((EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _)).symm
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((roStep (Q t e cyclic 0)).run start) _)
    exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _
  · have fresh (i : Fin 2) : start (Q t e cyclic i) = none := by
      cases h₀ : start (Q t e cyclic i) with
      | none => rfl
      | some a => exact (h ⟨i,by rw [h₀]; rfl⟩).elim
    rw [C.readPacket_fresh e cyclic w nonce digest start t (fresh 0) (fresh 1)]
    simp only [map_bind,map_pure]
    exact EvalDistEq.rfl

theorem prior_stopped (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    redact start <$> C.after e cyclic w nonce digest start =ᵈ
      C.simulateAfter e cyclic base start (C.visible w nonce digest) :=
  (C.redacted_real e cyclic w nonce digest start).trans
    ((C.privacy e cyclic base w nonce digest gen ok).map _)

theorem sim_redacted (p : Public L D Msg) :
    redact start <$> C.simulateAfter e cyclic base start p = C.simulateAfter e cyclic base start p := by
  rw [simulateAfter,Functor.map_map]
  exact congrArg (· <$> C.simulator p e cyclic base)
    (funext fun z => redact_idem start (some z,store start z))

theorem after_hit :
    Pr{let z ← C.after e cyclic w nonce digest start}[clash start z] =
      Pr{let t ← C.tapes}[Touched start (Q t e cyclic)] := by
  have law : (fun z => clash start z) <$> C.after e cyclic w nonce digest start =ᵈ
      (fun t => Touched start (Q t e cyclic)) <$> C.tapes := by
    simp only [after,twoRead,readPacket,map_bind,map_pure]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((roStep (Q t e cyclic 0)).run start) _)
    exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const
      ((roStep (Q t e cyclic 1)).run a.2) (pure (Touched start (Q t e cyclic)))
  simpa only [prEvent_map,id] using law.prEvent_eq id

theorem prior_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) {prior : Finset Addr} (h : C.Covers start nonce digest prior) :
    letI : MeasurableSpace Output := ⊤
    measureETVDist (C.after e cyclic w nonce digest start)
      (C.simulateAfter e cyclic base start (C.visible w nonce digest)) ≤
        (prior.card : ℝ≥0∞) / blsOrder := by
  refine redact_tv start ?_ ((C.after_hit e cyclic w nonce digest start).trans_le
    (C.touched_le e cyclic w nonce digest start h))
  rw [C.sim_redacted]
  exact C.prior_stopped e cyclic w nonce digest base start gen ok

include base in
theorem prior_twoCredentials (gen : Function.Surjective fun a : BLSScalar => a • base)
    (w' : Holder L Msg) (ok : C.Valid w e) (ok' : C.Valid w' e)
    (key : w.key = w'.key) (same : ∀ i, w.record (C.rev i) = w'.record (C.rev i))
    {prior : Finset Addr} (h : C.Covers start nonce digest prior) :
    letI : MeasurableSpace Output := ⊤
    measureETVDist (C.after e cyclic w nonce digest start)
      (C.after e cyclic w' nonce digest start) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  refine redact_tv start ?_ ((C.after_hit e cyclic w nonce digest start).trans_le
    (C.touched_le e cyclic w nonce digest start h))
  refine (C.redacted_real e cyclic w nonce digest start).trans ?_
  exact ((C.twoCredentials e cyclic base w nonce digest gen w' ok ok' key same).map
    (insertFresh start)).trans (C.redacted_real e cyclic w' nonce digest start).symm

end DeviceBinding.PSDate.Config
