-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PriorHistory

/-! # Growth of a mixed-table cover after one simulated presentation

Each scalar slot can add at most one address. The device simulator installs
answers only for the prefix of its candidate list paired with the root tape.
The argument includes early exits and the final restoration of old answers.
-/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec SharedBitFSPrivacy SharedBitWirePrivacy

set_option exponentiation.threshold 1024

private abbrev TableFor (Device : Type) := Cache Key (FieldWord × Device)

variable {Device : Type}

-- Monotonicity of the cover lets us reuse it after restoring the old replies.
private def Growth (start finish : TableFor Device) (scalars devices : Nat) : Prop :=
  ∀ prior : PriorAddresses, prior.Covers start → ∃ next : PriorAddresses,
    next.Covers finish ∧
    next.bbs.card + next.date.card + next.nym.card ≤ prior.bbs.card + prior.date.card + prior.nym.card + scalars ∧
    next.device.length ≤ prior.device.length + devices ∧
    ∀ cache : TableFor Device, prior.Covers cache → next.Covers cache

namespace Growth

variable {start mid finish : TableFor Device} {s d s' d' : Nat}

private theorem same : Growth start start s d :=
  fun prior cover => ⟨prior, cover, Nat.le_add_right .., Nat.le_add_right .., fun _ => id⟩

private theorem trans (first : Growth start mid s d) (second : Growth mid finish s' d') :
    Growth start finish (s + s') (d + d') := by
  intro prior cover
  obtain ⟨p, hp, sp, dp, mp⟩ := first prior cover
  obtain ⟨q, hq, sq, dq, mq⟩ := second p hp
  exact ⟨q, hq, by omega, by omega, fun c h => mq c (mp c h)⟩

private theorem weaken (g : Growth start finish s d) (hs : s ≤ s') (hd : d ≤ d') :
    Growth start finish s' d' := by
  intro prior cover
  obtain ⟨next, hn, sn, dn, mn⟩ := g prior cover
  exact ⟨next, hn, by omega, by omega, mn⟩

private theorem own_slot {slot : Fin 3} {prior : Finset ByteArray}
    (cover : CoversScalarSlot slot prior start) (text : ByteArray) (a : FieldWord × Device) :
    CoversScalarSlot slot (insert text prior) (Function.update start (scalarKey slot text) (some a)) := by
  intro q hq
  by_cases same : q = text
  · exact Finset.mem_insert.mpr (.inl same)
  rw [Function.update_of_ne ((scalarKey_inj slot).ne same)] at hq
  exact Finset.mem_insert_of_mem (cover q hq)

private theorem add_text {slot : Fin 3} {prior : Finset ByteArray}
    (cover : CoversScalarSlot slot prior start) (text : ByteArray) :
    CoversScalarSlot slot (insert text prior) start :=
  fun q hq => Finset.mem_insert_of_mem (cover q hq)

private theorem scalar (slot : Fin 3) (text : ByteArray) (a : FieldWord × Device) :
    Growth start (Function.update start (scalarKey slot text) (some a)) 1 0 := by
  intro prior cover
  have devices : ∀ key, ((Function.update start (scalarKey slot text) (some a)) (.inr key)).isSome →
      key ∈ prior.device := by
    intro key hit
    rw [Function.update_of_ne (scalarKey_ne_device slot text key).symm] at hit
    exact cover.device key hit
  fin_cases slot
  · refine ⟨{prior with bbs := insert text prior.bbs},
      ⟨own_slot cover.bbs text a, coversScalarSlot_update_other cover.date (by decide) _ _,
        coversScalarSlot_update_other cover.nym (by decide) _ _, devices⟩, ?_, le_rfl,
      fun _ h => ⟨add_text h.bbs text, h.date, h.nym, h.device⟩⟩
    dsimp only
    have := Finset.card_insert_le text prior.bbs
    omega
  · refine ⟨{prior with date := insert text prior.date},
      ⟨coversScalarSlot_update_other cover.bbs (by decide) _ _, own_slot cover.date text a,
        coversScalarSlot_update_other cover.nym (by decide) _ _, devices⟩, ?_, le_rfl,
      fun _ h => ⟨h.bbs, add_text h.date text, h.nym, h.device⟩⟩
    dsimp only
    have := Finset.card_insert_le text prior.date
    omega
  · refine ⟨{prior with nym := insert text prior.nym},
      ⟨coversScalarSlot_update_other cover.bbs (by decide) _ _,
        coversScalarSlot_update_other cover.date (by decide) _ _, own_slot cover.nym text a, devices⟩,
      ?_, le_rfl, fun _ h => ⟨h.bbs, h.date, add_text h.nym text, h.device⟩⟩
    dsimp only
    have := Finset.card_insert_le text prior.nym
    omega

private theorem device (key : LogicalDeviceKey) (a : FieldWord × Device) :
    Growth start (Function.update start (.inr key) (some a)) 0 1 := by
  intro prior cover
  refine ⟨{prior with device := key :: prior.device},
    ⟨coversScalarSlot_update_device cover.bbs _ _, coversScalarSlot_update_device cover.date _ _,
      coversScalarSlot_update_device cover.nym _ _, ?_⟩, le_rfl, le_rfl,
    fun _ h => ⟨h.bbs, h.date, h.nym, fun _ hit => List.mem_cons_of_mem _ (h.device _ hit)⟩⟩
  intro q hit
  by_cases eq : q = key
  · exact List.mem_cons.mpr (.inl eq)
  rw [Function.update_of_ne (mt Sum.inr.inj eq)] at hit
  exact List.mem_cons_of_mem _ (cover.device q hit)

private theorem install (start : TableFor Device) (keys : List Key) (raw : List (FieldWord × Device))
    (right : ∀ key ∈ keys, ∃ a : LogicalDeviceKey, key = .inr a) :
    Growth start (RootProgramming.install start (keys.zip raw)) 0 raw.length := by
  induction raw generalizing start keys with
  | nil => simpa only [List.zip_nil_right, List.length_nil, RootProgramming.install, List.foldl_nil] using
      (same (start := start) (s := 0) (d := 0))
  | cons a raw ih =>
    cases keys with
    | nil => exact same
    | cons key keys =>
      obtain ⟨k, rfl⟩ := right key List.mem_cons_self
      have step := (device (start := start) k a).trans
        (ih _ keys (fun x hx => right x (List.mem_cons_of_mem _ hx)))
      rw [Nat.add_comm 1] at step
      exact step

private theorem program {A : Type} (slot : Fin 3) (text : ByteArray) (keep : Bool)
    (out : A) (answer : FieldWord × Device) (cache : TableFor Device) :
    Growth cache (ScalarContinuation.program (scalarKey slot text) keep out answer cache).2 1 0 := by
  unfold ScalarContinuation.program
  split
  · exact scalar slot text answer
  · exact same

variable {L N U k : Nat} {cfg : TransferConfig}

private theorem bbs [SampleableType Device] (p : BbsPublic L N U) (base : BbsVectorPrivacy.Nonzero BlsG1)
    (x : BLSScalar) (cache : TableFor Device) {out : Option (BbsStageOutput L N) × TableFor Device}
    (ho : out ∈ support ((p.stageSim base x).run cache)) :
    Growth cache out.2 1 0 := by
  classical
  unfold BbsPublic.stageSim at ho
  split at ho
  · change out ∈ support (($ᵗ (FieldWord × Device)) >>= _) at ho
    obtain ⟨reply, _, hs⟩ := (mem_support_bind_iff _ _ _).mp ho
    rw [support_map] at hs
    obtain ⟨⟨_ | a, _⟩, _, rfl⟩ := hs
    · exact same
    · exact scalar 0 (bbsPortPayload p.request (p.fields a) (firstPort a)) reply
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
    exact same

private theorem tape_size {A : Type} [SampleableType A] (n : Nat) {raw : List A}
    (ho : raw ∈ support (RootProgramming.tape n)) : raw.length = n := by
  induction n generalizing raw with
  | zero =>
    simp [RootProgramming.tape] at ho
    subst raw
    rfl
  | succ n ih =>
    simp only [RootProgramming.tape, List.replicate_succ, List.mapM_cons, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨_, _, rest, hrest, rfl⟩ := ho
    exact congrArg Nat.succ (ih hrest)

variable (p : RegisteredStagePublic L N U k TomPoint cfg)

private theorem date (cache : TableFor p.DeviceReply)
    {out : Option (Agm.Range.Proof BLSScalar BlsG1) × TableFor p.DeviceReply}
    (ho : out ∈ support (p.dateStage.run cache)) :
    Growth cache out.2 1 0 := by
  simp only [RegisteredStagePublic.dateStage, dateSim, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨_, _, _, _, rfl⟩ := ho
  exact program _ _ _ _ _ _

private theorem nym (cache : TableFor p.DeviceReply)
    {out : Option (Pseudonym.Proof BLSScalar k) × TableFor p.DeviceReply}
    (ho : out ∈ support (p.pseudonymStage.run cache)) :
    Growth cache out.2 1 0 := by
  simp only [RegisteredStagePublic.pseudonymStage, pseudonymSim, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨_, _, _, _, rfl⟩ := ho
  exact program _ _ _ _ _ _

private theorem device_stage (cache : TableFor p.DeviceReply)
    {out : Option p.DeviceView × TableFor p.DeviceReply}
    (ho : out ∈ support (p.deviceStage.run cache)) :
    Growth cache out.2 0 p.deviceContext.sets := by
  classical
  simp only [RegisteredStagePublic.deviceStage, simMixedStage, simMixed, simProjected, StateT.run,
    mem_support_bind_iff, support_map, Set.mem_image] at ho
  obtain ⟨_, ⟨raw, hr, v, _, rfl⟩, rfl⟩ := ho
  have count := tape_size _ hr
  refine (install cache (enteredAddresses p.deviceContext (mixedEncoder p.deviceCodec) v) raw ?_).weaken
    le_rfl count.le
  intro key member
  rcases v with ⟨_, _ | ⟨_, _, _, _⟩⟩
  · simp [enteredAddresses] at member
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact ⟨_, rfl⟩

private theorem stages (x : BLSScalar) (cache : TableFor p.DeviceReply)
    {out : Option p.Output × TableFor p.DeviceReply}
    (ho : out ∈ support ((p.sim p.bbsBase x).run cache)) :
    Growth cache out.2 3 p.deviceContext.sets := by
  change out ∈ support ((p.bbs.stageSim p.bbsBase x).run cache >>= _) at ho
  obtain ⟨⟨ob, c₁⟩, hb, rest⟩ := (mem_support_bind_iff _ _ _).mp ho
  have g₁ : Growth cache c₁ 1 0 := bbs p.bbs p.bbsBase x cache hb
  cases ob
  · rw [support_pure, Set.mem_singleton_iff] at rest
    rw [rest]
    exact g₁.weaken (by decide) (Nat.zero_le _)
  change out ∈ support (p.dateStage.run c₁ >>= _) at rest
  obtain ⟨⟨od, c₂⟩, hd, rest⟩ := (mem_support_bind_iff _ _ _).mp rest
  have g₂ : Growth cache c₂ 2 0 := g₁.trans (date p c₁ hd)
  cases od
  · rw [support_pure, Set.mem_singleton_iff] at rest
    rw [rest]
    exact g₂.weaken (by decide) (Nat.zero_le _)
  change out ∈ support (p.pseudonymStage.run c₂ >>= _) at rest
  obtain ⟨⟨op, c₃⟩, hp, rest⟩ := (mem_support_bind_iff _ _ _).mp rest
  have g₃ : Growth cache c₃ 3 0 := g₂.trans (nym p c₂ hp)
  cases op
  · rw [support_pure, Set.mem_singleton_iff] at rest
    rw [rest]
    exact g₃.weaken le_rfl (Nat.zero_le _)
  change out ∈ support (p.deviceStage.run c₃ >>= _) at rest
  obtain ⟨⟨oe, c₄⟩, he, finish⟩ := (mem_support_bind_iff _ _ _).mp rest
  rw [support_pure, Set.mem_singleton_iff] at finish
  rw [finish]
  exact (g₃.trans (device_stage p c₃ he)).weaken le_rfl (Nat.zero_add _).le

private theorem restore {A : Type} {z : A × TableFor Device}
    (g : Growth start z.2 s d) : Growth start (keepHistory start z).2 s d := by
  intro prior cover
  obtain ⟨next, hn, sn, dn, mono⟩ := g prior cover
  have old := mono start cover
  have use_both (key : Key) {P : Prop} (left : (start key).isSome → P)
      (right : (z.2 key).isSome → P) (hit : ((keepHistory start z).2 key).isSome) : P := by
    cases eq : start key with
    | none => exact right (by simpa only [keepHistory, eq] using hit)
    | some a => exact left (by simp [eq])
  exact ⟨next, ⟨fun t => use_both _ (old.bbs t) (hn.bbs t),
    fun t => use_both _ (old.date t) (hn.date t), fun t => use_both _ (old.nym t) (hn.nym t),
    fun k => use_both _ (old.device k) (hn.device k)⟩, sn, dn, mono⟩

end Growth

namespace PublicParameters

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

private theorem projected_growth (nym : BlsG1) {n : Nat} (count : n = limbs)
    (start : MixedTable limbs base.transfer)
    (z : Option (Transcript L N k n) × MixedTable n base.transfer) (sets : Nat)
    (growth : Growth (transportTable count start) z.2 3 sets) :
    Growth start (wireProjection ctx nym count z).2 3 sets := by
  subst n
  exact growth

private theorem priorSimNext_growth (start : MixedTable limbs base.transfer) (x : BLSScalar)
    (prepared : Option (Fin N → BlsG1)) {out : WireObservation limbs base.transfer}
    (ho : out ∈ support (pub.priorSimNext start x prepared)) :
    Growth start out.2 3 pub.transferSets := by
  cases prepared with
  | none =>
    rw [priorSimNext, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
    exact Growth.same
  | some D =>
    rw [priorSimNext, priorSimBytes] at ho
    split at ho
    · rename_i count
      rw [support_map] at ho
      obtain ⟨z, hz, rfl⟩ := ho
      exact projected_growth (ctx := ctx) pub.nym count start z pub.transferSets
        (Growth.stages (pub.stages D) x _ hz)
    · rw [support_pure, Set.mem_singleton_iff] at ho
      rw [ho]
      exact Growth.same

/-- A simulated presentation adds at most three scalar addresses and
at most one device address per transfer set, including aborted runs.
This cover can be used for a later presentation on the same table. -/
theorem simulatorAfter_growth (start : MixedTable limbs base.transfer) (x : BLSScalar)
    (prior : PriorAddresses) (cover : prior.Covers start)
    {out} (ho : out ∈ support (pub.simulatorAfter start x)) :
    ∃ next : PriorAddresses, next.Covers out.2 ∧
      next.bbs.card + next.date.card + next.nym.card ≤ prior.bbs.card + prior.date.card + prior.nym.card + 3 ∧
      next.device.length ≤ prior.device.length + pub.transferSets := by
  rw [simulatorAfter, support_map] at ho
  obtain ⟨z, hz, rfl⟩ := ho
  unfold publicPreparation at hz
  obtain ⟨_, _, hnext⟩ := (mem_support_bind_iff _ _ _).mp hz
  have sim := pub.priorSimNext_growth start x _ hnext
  obtain ⟨next, hn, sn, dn, _⟩ := Growth.restore (z := z) sim prior cover
  exact ⟨next, hn, sn, dn⟩

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1
