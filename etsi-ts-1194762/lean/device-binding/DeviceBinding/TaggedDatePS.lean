-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TaggedDate
import DeviceBinding.DatePreparedPS

/-! # Pointcheval–Sanders on the common schedule

The prover always makes both calls. The public cell of the credential
is computed by the verifier from its proof. The public DATE cell is the
one reconstructed by TaggedDate, with the right summand as its tag. -/

namespace DeviceBinding.PSDate.Config
open Star Socket Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (n : PluginNonce) (h : BindingDigest) (r : Fin N → BLSScalar)

abbrev CredentialTape (L N : ℕ) := BLSScalarˣ × BLSScalar × PS.Secrets BLSScalar L N

local notation "Seed" => CredentialTape L N
local notation "CoreResult" => PS.Transcript BLSScalar BlsG1 GT FieldWord L N D
local notation "Key" => Address GT L N D
local notation "P" => C.visible w n h
local notation "V" => C.vector w r
local notation "S" => C.statement P V

noncomputable local instance taggedUnitSampler : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def taggedCore : Tagged.Role Seed CoreResult Key FieldWord where
  tape := do
    let a ← $ᵗ BLSScalarˣ
    let t ← $ᵗ BLSScalar
    let m ← $ᵗ (PS.Secrets BLSScalar L N)
    pure (a,t,m)
  ask u := some (.inl (S,PS.announcement e C.base C.pg S
    (PS.blind w.signature (u.1 : BLSScalar) u.2.1) u.2.2))
  answer u b :=
    let a := PS.blind w.signature (u.1 : BLSScalar) u.2.1
    (PS.announcement e C.base C.pg S a u.2.2,b,
      PS.respond a u.2.2 (C.fullVector w,u.2.1,r) (scalarAnswer b))
  cell z := some (.inl (S,(C.coreFs e).firstMsg S z.2.2),z.2.1)

def taggedDate : Tagged.Role (Privacy.Board C.date) TaggedDate.View Key FieldWord :=
  TaggedDate.role C.date C.pg (C.dateInput P V) cyclic (C.dateOpening w r) Sum.inr

noncomputable def taggedJoin (a : CoreResult) (b : TaggedDate.View) :=
  some (C.display e (assemble P V a b))

theorem tagged_readback (ok : C.Valid w e) :
    (C.taggedCore e w n h r).Readback := by
  intro u b
  have auth : PS.Admitted e C.base C.pg S w.signature (C.fullVector w) r :=
    ⟨ok.issued,rfl,rfl⟩
  exact congrArg (fun z => some ((Sum.inl (S,z) : Key),b))
    (PS.agreed_first e _ _ _ u.2.1 u.2.2 auth u.1.ne_zero (scalarAnswer b))

theorem tagged_apart :
    (C.taggedCore e w n h r).Apart (C.taggedDate (GT := GT) cyclic w n h r) := by
  intro u t i j ha hb
  rw [← Option.some.inj ha,← Option.some.inj hb]
  exact Sum.inr_ne_inl

theorem tagged_local (ok : C.Valid w e) (base : BlsG1)
    (gen : Function.Surjective fun a : BLSScalar => a • base) :
    (C.taggedCore e w n h r).fresh =ᵈ
      PS.simulator e C.base C.pg S ($ᵗ FieldWord) scalarAnswer base := by
  have auth : PS.Admitted e C.base C.pg S w.signature (C.fullVector w) r :=
    ⟨ok.issued,rfl,rfl⟩
  refine EvalDistEq.trans ?_
    (PS.fresh_query e C.base C.pg S ($ᵗ FieldWord) scalarAnswer base gen auth)
  simp only [Tagged.Role.fresh,taggedCore,bind_assoc,pure_bind,PS.real]
  exact EvalDistEq.rfl

variable [DecidableEq (Address GT L N D)] (σ : Table GT L N D)

theorem tagged_run (ok : C.Valid w e) :
    C.startAt e cyclic w n σ h r = Tagged.play σ (C.taggedJoin e w n h r)
      (C.taggedCore e w n h r) (C.taggedDate cyclic w n h r) := by
  simp only [startAt,suffix,map_bind,Tagged.play,taggedCore,bind_assoc,pure_bind]
  refine bind_congr fun a => bind_congr fun b => bind_congr fun m => bind_congr fun t => ?_
  let u : C.Tape := ⟨r,a,b,m,t⟩
  simp only [readPacket,map_bind,map_pure,Tagged.attempt,taggedDate,TaggedDate.role]
  refine bind_congr fun x => bind_congr fun y => ?_
  have eq : C.display e (C.answer w n h u cyclic (words x.1 y.1)) =
      (C.answer w n h u cyclic (words x.1 y.1),C.queries w n h u e cyclic) :=
    Prod.ext rfl (funext fun i => C.readback w n h u e cyclic ok (words x.1 y.1) i)
  exact congrArg (fun z => (pure (some z,y.2) : ProbComp _)) eq.symm

theorem tagged_prior (base : BlsG1) :
    C.fakeAt e cyclic base σ P V =
      Tagged.simulate σ (C.taggedJoin e w n h r)
        (C.taggedCore e w n h r).cell (C.taggedDate cyclic w n h r).cell
        (PS.simulator e C.base C.pg S ($ᵗ FieldWord) scalarAnswer base)
        (Privacy.dateSimulator C.date C.pg (C.dateInput P V) cyclic) := by
  simp only [fakeAt,simulateAt,map_bind,map_pure,Tagged.simulate]
  refine bind_congr fun a => bind_congr fun b => ?_
  let v := C.display e (assemble P V a b)
  have th : Touched σ v.2 ↔ ((σ (v.2 0)).isSome || (σ (v.2 1)).isSome) = true := by
    simp only [Touched,Bool.or_eq_true]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hi|hi)
      · exact ⟨0,hi⟩
      · exact ⟨1,hi⟩
  change pure (insertFresh σ v) = pure (if ((σ (v.2 0)).isSome ||
    (σ (v.2 1)).isSome) = true then (none,σ) else (some v,store σ v))
  simp only [insertFresh,redact,clash,th]

theorem tagged_clear (ok : C.Valid w e) (base : BlsG1)
    (gen : Function.Surjective fun a : BLSScalar => a • base)
    (clear : ∀ a : Key, C.named n a V → σ a = none) :
    C.startAt e cyclic w n σ h r =ᵈ C.fakeAt e cyclic base σ P V := by
  rw [C.tagged_run e cyclic w n h r σ ok,C.tagged_prior e cyclic w n h r σ base]
  have valid := dateWitness_related C.date C.pg (C.dateInput P V) cyclic
    (C.dateOpening w r) rfl ok.lower ok.upper
  refine Tagged.local_simulation _ _ _ _ (C.tagged_readback e w n h r ok)
    (TaggedDate.readback C.date C.pg (C.dateInput P V) cyclic (C.dateOpening w r) Sum.inr)
    (C.tagged_apart e cyclic w n h r) ?_ ?_ _ _
    (C.tagged_local e w n h r ok base gen)
    (TaggedDate.simulation C.date C.pg (C.dateInput P V) cyclic (C.dateOpening w r) Sum.inr valid)
  · intro u i hi
    rw [← Option.some.inj hi]
    exact clear _ ⟨⟨h,rfl⟩,rfl⟩
  · intro t j hj
    rw [← Option.some.inj hj]
    exact clear _ ⟨h,_,rfl⟩

end DeviceBinding.PSDate.Config
