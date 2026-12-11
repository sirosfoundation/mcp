-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativeShakeFamily
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount S T U V honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
local notation "Ix" => PhaseIndex limbs S T U V
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U)

local notation "Row" => LayoutRow base × WalletLog honest

/-- The measured physical SHAKE miss, computed solely from the oldest
returned row and the public registered schedule. -/
def rowsShakeLoss (prior : BindingDigest → Option Prefix128) (rows : List Row) (S T U V : Nat) : Prop :=
  ∃ (org : Row) (c : Center) (a : Obs),
    rows.getLast? = some org ∧ rowCenter base org = some c ∧ org.1.parsed = some a ∧
    check a = true ∧ prior c.binding = none ∧ (∀ z, pickRegistered base p fits check S T U V rows = some z → z.shake = none)

private theorem lastRows (report : Ix → Row) :
    (evalCollect report (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []).getLast? =
      some (report (.inl ())) := by
  let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
  have stable (m j : Nat) (newer : List Row) (e : Row) :
      (evalCollect report pick m j (newer ++ [e])).getLast? = some e := by
    induction m generalizing j newer with
    | zero => simp [evalCollect]
    | succ m ih => exact ih (j+1) (report (pick j (newer ++ [e]))::newer)
  unfold passCount
  rw [Nat.one_add]
  exact stable _ 1 [] _

private theorem registeredAt_obs (sha : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (wire : ByteArray)
    (b : Obs) (h : (registeredAt base I v parsed req source sha sh p pk nonce wire).parsed = some b) :
    b = fixedObservation (profile := p) base.pedersen v sha sh parsed b.output := by
  apply registeredRaw_exact base I v parsed req source p pk nonce sha sh (pure wire) b
  rw [registeredRaw_read]
  exact h

/-- On every supported common physical family, sampling the unseen canonical
SHAKE cells and the candidate words bounds losing the actual native
SHAKE sibling on original accepted rows with unpinned roots. The original,
recovering program, private tape, signing replies, and trial outputs are tied
to one execution family for every possible draw. -/
theorem nativeShakeFamily_miss (H : ByteArray → BindingDigest) (ext : ByteArray → Prefix128)
    (tab : Key honest → Reply) (client : OracleComp (WalletClient honest) ByteArray)
    (F : ShakeInputs limbs S T U V → Row) (prior : BindingDigest → Option Prefix128) (q h : Nat) :
    let P := registeredRow base I v parsed req source p pk nonce client
    let run := shakePhaseRun base.transfer.reps H ext tab (S := S) (T := T) (U := U) (V := V) (limbs := limbs) P
    IsQueryBoundP P asksShake q → F ∈ support (fixedTape.eagerTable run) →
    Pr{let z ← (do let d ← drawWords
                   Prod.mk d <$> ($ᵗ (Fin S → Prefix128)))}[
      let report := fun j => F (filled prior z.1,z.2,j)
      let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 []
      rowsShakeLoss base p fits check prior rows S T U V ] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h S := by
  intro P run budget hf
  let orig := fun d : DigestWords => F (d,fun _ => 0,.inl ())
  let sha := H ∘ replayAddress 0
  obtain ⟨R,rank,same,outputs,phases⟩ := nativeShakeFamily base I v parsed req source p pk nonce H ext tab client F q budget hf
  let score := fun z : Row => z.1.parsed.any check
  let root := fun z : Row => parsedRoot z.1.parsed
  let good := fun z : Row => score z && (prior (root z)).isNone
  let raw := fun d : DigestWords => orig (filled prior d)
  let coins := do
    let d ← drawWords
    Prod.mk d <$> ($ᵗ (Fin S → Prefix128))
  let draw := fun z : DigestWords × (Fin S → Prefix128) =>
    (z.1, firstPassing (partnerTest raw good root (fun _ w => w) z.1) z.2)
  have collapse : runAt (withPrefix prior R) = raw := funext fun d => (withPrefix_run prior R d).trans (same _)
  have drawLaw : attempt (withPrefix prior R) good root (fun _ w => w) S = draw <$> coins := by
    simp only [attempt,collapse,draw,coins,map_bind,Functor.map_map]
    rfl
  have bound := shake_miss prior R score root q h S rank
  change Pr{let z ← attempt (withPrefix prior R) good root (fun _ w => w) S}[good (runAt (withPrefix prior R) z.1) = true ∧ z.2 = none] ≤ _ at bound
  rw [drawLaw,prEvent_map,collapse] at bound
  apply (prEvent_mono coins _ _ ?_).trans bound
  rintro ⟨d,xs⟩ ⟨old,c,a,last,hc,ha,valid,fresh,miss⟩
  let cd := filled prior d
  let report := fun j : Ix => F (cd,xs,j)
  let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []
  have oldest := lastRows base p report
  have eqOld : old = report (.inl ()) := Option.some.inj (last.symm.trans oldest)
  subst old
  have original : report (.inl ()) = orig cd := (phases cd xs).1
  have parsedOrig : (orig cd).1.parsed = some a := (congrArg (fun z : Row => z.1.parsed) original).symm.trans ha
  obtain ⟨wire,rowRead⟩ := outputs cd
  have seed : (report (.inl ())).1.forkCenter = some c := by
    unfold rowCenter at hc
    cases accepted : (report (.inl ())).1.original.accepted with
    | none => simp [accepted] at hc
    | some _ => simpa [accepted] using hc
  have center : c.binding = a.binding := by
    rw [original,rowRead] at seed
    have observed := (congrArg (fun z : LayoutRow base => z.parsed) rowRead).symm.trans parsedOrig
    change Option.map _ (registeredAt base I v parsed req source sha (joinedShake ext cd) p pk nonce wire).parsed = some c at seed
    rw [observed,Option.map_some] at seed
    exact (congrArg Center.binding (Option.some.inj seed)).symm
  have rootEq : root (raw d) = c.binding := by
    change parsedRoot (orig cd).1.parsed = _
    rw [parsedOrig]
    exact center.symm
  refine ⟨?_,?_⟩
  · change (score (raw d) && (prior (root (raw d))).isNone) = true
    rw [rootEq,fresh]
    simpa [score,raw,cd,parsedOrig] using valid
  · change firstPassing (partnerTest raw good root (fun _ w => w) d) xs = none
    apply (firstPassing_none _ _).mpr
    intro i
    have before := registeredAt_obs base I v parsed req source p pk nonce sha (joinedShake ext cd) wire a
      ((congrArg (fun z : LayoutRow base => z.parsed) rowRead).symm.trans parsedOrig)
    let job := fun i : Fin S => (.inr (.inl (c.binding,i)) : Ix)
    have patched (i : Fin S) : report (job i) = orig (Function.update cd c.binding (xs i)) := (phases cd xs).2 _ _
    have after (i : Fin S) (b : Obs) (hit : (report (job i)).1.parsed = some b) :
        b = fixedObservation (profile := p) base.pedersen v sha
          (Function.update (joinedShake ext cd) (ShakeProjection.address c.binding) (xs i)) parsed b.output := by
      obtain ⟨other,read⟩ := outputs (Function.update cd c.binding (xs i))
      rw [patched,read] at hit
      rw [← joinedShake_update]
      exact registeredAt_obs base I v parsed req source p pk nonce sha _ other b hit
    let project := fun z : Row => z.1.parsed
    have selected := nativeShake_index base I v parsed p (joinedShake ext cd) fits check report project (rowCenter base)
      c a sha xs hc center.symm before after
    have size : (choices (limbs := limbs) p S T U V c).length+1 = passCount p limbs S T U V := by
      rw [choices_length]
      cases p <;> unfold passCount <;> simp only <;> omega
    dsimp only at selected
    rw [size] at selected
    have native : nativeShake (S := S) (T := T) (U := U) (V := V) base p fits check c a project rows = none := by
      have m := miss
      change ∀ z, pickRegistered base p fits check S T U V rows = some z → z.shake = none at m
      unfold pickRegistered at m
      simp only [show rows.getLast? = some (report (.inl ())) from oldest,bind,Option.bind_some,hc,ha,Option.pure_def] at m
      exact m _ rfl
    rw [selected] at native
    have absent := (firstPassing_none _ _).mp (Option.map_eq_none_iff.mp native) i
    have atRoot : joinedShake ext cd (ShakeProjection.address c.binding) = d c.binding := by simp [cd,filled,fresh,joinedShake]
    have changed : raw (Function.update d c.binding (xs i)) = report (job i) :=
      (congrArg orig (prefix_update prior d c.binding (xs i) fresh)).trans (patched i).symm
    rw [atRoot] at absent
    unfold partnerTest
    dsimp only
    rw [rootEq,changed]
    by_cases ne : xs i ≠ d c.binding
    · by_cases eq : root (report (job i)) = c.binding
      · change (decide (xs i ≠ d c.binding) && (score (report (job i)) && (prior (root (report (job i)))).isNone) && decide (root (report (job i)) = c.binding) && decide (xs i ≠ d c.binding)) = false
        simpa [ne,eq,fresh,root,score,project,job] using absent
      · simp [eq]
    · simp [ne]

end DeviceBinding.AnonymousEnrollment.Search
