-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmPrivacy
import DeviceBinding.PSDateTable

/-! # From sampled challenge words to the real three-read lazy table

The pre-read identity abort leaves the whole table intact. On success
the reader reconstructs the queries, each reply is present, and every
prior answer is preserved. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

abbrev Table (GT : Type) (L N D : ℕ) := Cache (Address GT L N D) FieldWord

open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Q" => C.queries e w nonce digest
local notation "A" => C.answer w nonce digest

open PSDate.Config (step_data fresh_step)

theorem distinct_queries (t : C.Tape) :
    Q t cyclic 1 ≠ Q t cyclic 0 ∧ Q t cyclic 2 ≠ Q t cyclic 0 ∧
      Q t cyclic 2 ≠ Q t cyclic 1 := by
  refine ⟨Sum.inr_ne_inl,Sum.inr_ne_inl,fun h => ?_⟩
  have E : (1 : Fin 2) = 0 := (Prod.mk.inj (Sum.inr.inj h)).1
  exact one_ne_zero E

variable [DecidableEq (Address GT L N D)]

def store (start : Cache₃) (v : V) : Cache₃ :=
  Function.update (Function.update (Function.update start (v.2 0) (some (v.1.2 0)))
    (v.2 1) (some (v.1.2 1))) (v.2 2) (some (v.1.2 2))

def completeView (start : Cache₃) : Option V → Option V × Cache₃
  | none => (none,start)
  | some v => (some v, store start v)

def readPacket (start : Cache₃) (t : C.Tape) : ProbComp (Option V × Cache₃) :=
  if C.keep t.mask then do
    let addr := Q t cyclic
    let (a,t₁) ← (roStep (addr 0)).run start
    let (b,t₂) ← (roStep (addr 1)).run t₁
    let (c,t₃) ← (roStep (addr 2)).run t₂
    pure (some (A t cyclic (words a b c),addr),t₃)
  else pure (none,start)

theorem readPacket_fresh (start : Cache₃) (t : C.Tape)
    (fresh : ∀ i, start (Q t cyclic i) = none) :
    C.readPacket e w nonce digest cyclic start t =ᵈ
      completeView start <$> C.fresh e w nonce digest cyclic t := by
  simp only [readPacket,Config.fresh,map_bind,map_pure]
  by_cases good : C.keep t.mask = true
  · rw [ite_eq_left good, fresh_step _ _ (fresh 0)]
    simp only [bind_assoc,pure_bind,ite_eq_left good]
    refine EvalDistEq.bind_right _ fun a => ?_
    obtain ⟨ba,ca,cb⟩ := C.distinct_queries e w nonce digest cyclic t
    rw [fresh_step _ _ ((Function.update_of_ne ba _ _).trans (fresh 1))]
    simp only [bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun b => ?_
    rw [fresh_step _ _ ((Function.update_of_ne cb _ _).trans
      ((Function.update_of_ne ca _ _).trans (fresh 2)))]
    simp only [bind_assoc,pure_bind]
    exact EvalDistEq.rfl
  · simp only [ite_eq_right good,completeView]
    symm
    iterate 2 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _

noncomputable def threeRead (start : Cache₃) : ProbComp (Option V × Cache₃) :=
  C.tapes >>= C.readPacket e w nonce digest cyclic start

theorem threeRead_empty :
    C.threeRead e w nonce digest cyclic (fun _ => none) =ᵈ
      completeView (fun _ => none) <$> C.play e w nonce digest cyclic := by
  rw [threeRead,play,map_bind]
  exact EvalDistEq.bind_right _ fun t =>
    C.readPacket_fresh e w nonce digest cyclic (fun _ => none) t (fun _ => rfl)

noncomputable def tableSim (p : Public L D Msg) : ProbComp (Option V × Cache₃) :=
  completeView (fun _ => none) <$> C.simulator e cyclic base p

theorem table_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    C.threeRead e w nonce digest cyclic (fun _ => none) =ᵈ
      C.tableSim e cyclic base (C.visible w nonce digest) :=
  (C.threeRead_empty e w nonce digest cyclic).trans
    ((C.privacy e w nonce digest cyclic base gen ok).map _)

include base in
theorem table_twoCredentials (gen : Function.Surjective fun a : BLSScalar => a • base)
    (w' : Holder L Msg) (ok : C.Valid e w) (ok' : C.Valid e w')
    (key : w.key = w'.key) (same : ∀ i, w.record (C.rev i) = w'.record (C.rev i))
    (scope : C.nym w = C.nym w') :
    C.threeRead e w nonce digest cyclic (fun _ => none) =ᵈ
      C.threeRead e w' nonce digest cyclic (fun _ => none) :=
  (C.threeRead_empty e w nonce digest cyclic).trans
    (((C.twoCredentials e w nonce digest cyclic base gen w' ok ok' key same scope).map
      (completeView (fun _ => none))).trans (C.threeRead_empty e w' nonce digest cyclic).symm)

theorem read_support (ok : C.Valid e w) (start : Cache₃) (t : C.Tape) {z : Option V × Cache₃}
    (h : z ∈ support (C.readPacket e w nonce digest cyclic start t)) :
    (z.1 = none ↔ C.keep t.mask ≠ true) ∧ (z.1 = none → z.2 = start) ∧
    (∀ j a, start j = some a → z.2 j = some a) ∧
    (∀ v, z.1 = some v →
      (C.setting e).accepts v.1 v.1.2 = true ∧
      v.2 = Q t cyclic ∧
      (∀ i, (C.setting e).hashOf i v.1 = v.2 i ∧ z.2 (v.2 i) = some (v.1.2 i)) ∧
      (∀ j, j ≠ v.2 0 → j ≠ v.2 1 → j ≠ v.2 2 → z.2 j = start j)) := by
  unfold readPacket at h
  split at h
  next good =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨⟨a,u⟩,ha,⟨b,v⟩,hb,⟨c,x⟩,hc,rfl⟩ := h
    obtain ⟨ac,hac,hau⟩ := step_data _ _ ha
    obtain ⟨bc,hbc,hbu⟩ := step_data _ _ hb
    obtain ⟨cc,hcc,hcu⟩ := step_data _ _ hc
    refine ⟨by simp [good],(fun h => by cases h),fun j y hy => hcc j y (hbc j y (hac j y hy)),?_⟩
    intro view he
    cases he
    refine ⟨C.passes e w nonce digest t cyclic ok good (words a b c),rfl,
      fun i => ⟨C.readback e w nonce digest t cyclic ok (words a b c) i,?_⟩,
      fun j hn hm hr => (hcu j hr).trans ((hbu j hm).trans (hau j hn))⟩
    fin_cases i
    · exact hcc _ _ (hbc _ _ ac)
    · exact hcc _ _ bc
    · exact cc
  next bad =>
    rw [support_pure,Set.mem_singleton_iff] at h
    subst z
    simp [bad]

end Config

end DeviceBinding.PSDatePm
