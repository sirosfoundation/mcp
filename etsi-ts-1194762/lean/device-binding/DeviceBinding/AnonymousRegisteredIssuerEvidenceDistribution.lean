-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerEvidenceAdversary

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The game with honest enrollment keys fixed, retaining its successful
signing log jointly with every physical row and registered evidence field. -/
noncomputable def registeredIssuerGameEvidenceForKeys (keys : Fin honest → EnrollmentSecret)
    (k : I.K) (p : Profile) (S T U V : Nat) :
    ProbComp (Option E × List (Fin L → BLSScalar)) := do
  let z ← (simulateQ (signImpl I k)
    ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive
      (G1 := BlsG1) (L := L) (replayAddress 0))
      (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre
        (honestPublicKey ∘ keys) (I.pk k))).run
        (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[]))).run []
  match z.1.1 with
  | none => pure (none,z.2)
  | some ctx => do
    let n ← ($ᵗ Nonce)
    let rows ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V z.1.2.1.2 (fun _ => [])) z.1.2.1.1
    pure (registeredEvidence base I schema p ctx n z.1.2.2 rows,z.2)

theorem registeredIssuerGameEvidenceAt_run_forKeys (k : I.K) (p : Profile)
    (S T U V : Nat) :
    (simulateQ (signImpl I k)
      (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
        wallet encode (I.pk k) p S T U V)).run [] =
    (do let keys ← sampleHonestKeys honest
        registeredIssuerGameEvidenceForKeys base I v parsed req source schema choose pre
          wallet encode keys k p S T U V) := by
  exact registeredIssuerGameEvidenceAt_run base I v parsed req source schema choose pre
    wallet encode k p S T U V

theorem registeredEvidenceKeyedForKeys_game (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
        registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode
          keys p S T U V) (fun _ => none) =ᵈ
    (do let k ← I.keyGen
        (fun z : Option E × List (Fin L → BLSScalar) => z.1.map (Prod.mk k)) <$>
          registeredIssuerGameEvidenceForKeys base I v parsed req source schema choose pre
            wallet encode keys k p S T U V) := by
  have law := registeredEvidenceKeyedForKeys_signGame base I v parsed req source
    schema choose pre wallet encode keys p S T U V
  apply law.trans
  simp only [registeredIssuerGameEvidenceForKeys, map_bind, bind_map_left]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  intro z
  cases h : z.1.1 with
  | none => simp [h]
  | some ctx => simp [h, map_bind, bind_map_left]

/-- The full actual keyed evidence run is the issuer BBS game adversary,
with independent honest-key sampling moved inside the challenger game. -/
theorem registeredEvidenceKeyedRun_game (p : Profile) (S T U V : Nat) :
    registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode
      p S T U V =ᵈ
    (do let k ← I.keyGen
        let z ← (simulateQ (signImpl I k)
          (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
            wallet encode (I.pk k) p S T U V)).run []
        pure (z.1.map (Prod.mk k))) := by
  unfold registeredEvidenceKeyedRun
  have law := EvalDistEq.bind_right (sampleHonestKeys honest)
    (fun keys => registeredEvidenceKeyedForKeys_game base I v parsed req source
      schema choose pre wallet encode keys p S T U V)
  apply law.trans
  have swap := OracleComp.EvalDistEq.bind_bind_swap
    (sampleHonestKeys honest) I.keyGen
    (fun keys k => (fun (z : Option E × List (Fin L → BLSScalar)) =>
      z.1.map (Prod.mk k)) <$>
      registeredIssuerGameEvidenceForKeys base I v parsed req source schema choose pre
        wallet encode keys k p S T U V)
  apply swap.trans
  apply EvalDistEq.bind_right
  intro k
  rw [registeredIssuerGameEvidenceAt_run_forKeys base I v parsed req source schema
    choose pre wallet encode k p S T U V]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact EvalDistEq.rfl

local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- Total public T4/T5 outputs from the exact selected registered row. -/
noncomputable def registeredIssuerOutputs (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) (e : E) :
    (((Fin L → BLSScalar) × BlsG1 × BLSScalar) × BLSScalar) :=
  match pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
    check S T U V e.rows with
  | none => ((0,0,0),0)
  | some z =>
    match z.original.1.parsed with
    | none => ((0,0,0),0)
    | some a => (unexplainedForgeOutput base I v p S T U V z a,
                 unexplainedKeyOutput base I v p S T U V z a)

theorem registeredIssuerOutputs_selected (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) (e : E)
    (z : PickedRows Row p limbs S T U V) (a : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a) :
    registeredIssuerOutputs base I v schema p S T U V valid check e =
      (unexplainedForgeOutput base I v p S T U V z a,
       unexplainedKeyOutput base I v p S T U V z a) := by
  simp [registeredIssuerOutputs,picked,parsedRow]

noncomputable def registeredIssuerForgeChoice (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) (out : Option E) :
    (Fin L → BLSScalar) × BlsG1 × BLSScalar :=
  match out with
  | none => (0,0,0)
  | some e => (registeredIssuerOutputs base I v schema p S T U V valid check e).1

noncomputable def registeredIssuerKeyChoice (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) (out : Option E) : BLSScalar :=
  match out with
  | none => 0
  | some e => (registeredIssuerOutputs base I v schema p S T U V valid check e).2

noncomputable def registeredIssuerForger (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) (pk : I.PK) :
    OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L)
      ((Fin L → BLSScalar) × BlsG1 × BLSScalar) :=
  registeredIssuerForgeChoice base I v schema p S T U V valid check <$>
    registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre wallet encode
      pk p S T U V

noncomputable def registeredIssuerKeyer (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) (pk : I.PK) :
    OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) BLSScalar :=
  registeredIssuerKeyChoice base I v schema p S T U V valid check <$>
    registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre wallet encode
      pk p S T U V

theorem registeredIssuerForger_signBudget (p : Profile) (S T U V qSign : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign)
    (pk : I.PK) :
    IsQueryBoundP (registeredIssuerForger base I v parsed req source schema choose pre wallet
      encode p S T U V valid check pk)
      (fun q : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain => q.isRight = true) qSign := by
  unfold registeredIssuerForger
  rw [isQueryBoundP_map_iff]
  exact registeredIssuerGameEvidenceAt_signBudget base I v parsed req source schema choose
    pre wallet encode pk p S T U V qSign issueCount

theorem registeredIssuerKeyer_signBudget (p : Profile) (S T U V qSign : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign)
    (pk : I.PK) :
    IsQueryBoundP (registeredIssuerKeyer base I v parsed req source schema choose pre wallet
      encode p S T U V valid check pk)
      (fun q : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain => q.isRight = true) qSign := by
  unfold registeredIssuerKeyer
  rw [isQueryBoundP_map_iff]
  exact registeredIssuerGameEvidenceAt_signBudget base I v parsed req source schema choose
    pre wallet encode pk p S T U V qSign issueCount


/-- Exact T4 BBS game outcome for the selected public output. The challenger
log is retained rather than replaced by an assumed issuance list. -/
theorem registeredIssuerForger_game (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    forgeExp I v.core.sg
      (registeredIssuerForger base I v parsed req source schema choose pre wallet encode
        p S T U V valid check) =
    (do let k ← I.keyGen
        let z ← (simulateQ (signImpl I k)
          (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
            wallet encode (I.pk k) p S T U V)).run []
        let f := registeredIssuerForgeChoice base I v schema p S T U V valid check z.1
        pure (decide (SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
          f.1 ∉ z.2))) := by
  classical
  unfold forgeExp registeredIssuerForger
  apply bind_congr
  intro k
  rw [simulateQ_map, StateT.run_map]
  simp only [bind_map_left, map_bind]
  apply bind_congr
  intro z
  let f := registeredIssuerForgeChoice base I v schema p S T U V valid check z.1
  by_cases h : SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ z.2 <;> simp [f,h]

/-- Exact T5 BBS key game outcome for the selected public scalar. -/
theorem registeredIssuerKeyer_game (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    keyExp I
      (registeredIssuerKeyer base I v parsed req source schema choose pre wallet encode
        p S T U V valid check) =
    (do let k ← I.keyGen
        let z ← (simulateQ (signImpl I k)
          (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
            wallet encode (I.pk k) p S T U V)).run []
        pure (decide
          (registeredIssuerKeyChoice base I v schema p S T U V valid check z.1 = I.sk k))) := by
  unfold keyExp registeredIssuerKeyer
  apply bind_congr
  intro k
  rw [simulateQ_map, StateT.run_map]
  simp only [bind_map_left, map_bind]


/-- The complete issuer game trace retains the sampled key, public evidence
and exact successful BBS signing log in one joint run. -/
noncomputable def registeredIssuerGameTrace (p : Profile) (S T U V : Nat) :
    ProbComp (I.K × (Option E × List (Fin L → BLSScalar))) := do
  let k ← I.keyGen
  let z ← (simulateQ (signImpl I k)
    (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre wallet encode
      (I.pk k) p S T U V)).run []
  pure (k,z)

/-- Erasing only the challenger history recovers the full actual keyed
evidence distribution, including registration aborts. -/
theorem registeredEvidenceKeyedRun_gameTrace (p : Profile) (S T U V : Nat) :
    registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode
      p S T U V =ᵈ
    (fun t : I.K × (Option E × List (Fin L → BLSScalar)) =>
      t.2.1.map (Prod.mk t.1)) <$>
      registeredIssuerGameTrace base I v parsed req source schema choose pre wallet encode
        p S T U V := by
  apply (registeredEvidenceKeyedRun_game base I v parsed req source schema choose pre
    wallet encode p S T U V).trans
  simp only [registeredIssuerGameTrace, map_bind, map_pure, bind_map_left]
  exact EvalDistEq.rfl

/-- T4's game advantage is exactly the selected output signature equation
and freshness event on the challenger's successful signing log. -/
theorem registeredIssuerForger_advantage (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    adv (forgeExp I v.core.sg
      (registeredIssuerForger base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) =
    Pr{let t ← (registeredIssuerGameTrace base I v parsed req source schema choose pre
      wallet encode p S T U V)}[
      let f := registeredIssuerForgeChoice base I v schema p S T U V valid check t.2.1;
      SigEq v.core.sg (I.dom (I.pk t.1)) (I.sk t.1) f.1 f.2.1 f.2.2 ∧ f.1 ∉ t.2.2] := by
  classical
  unfold adv
  rw [registeredIssuerForger_game]
  refine Eq.trans ?_ (Socket.prEvent_bind_pure_congr
    (registeredIssuerGameTrace base I v parsed req source schema choose pre wallet encode p S T U V)
    (fun t => pure (decide (let f :=
      registeredIssuerForgeChoice base I v schema p S T U V valid check t.2.1
      SigEq v.core.sg (I.dom (I.pk t.1)) (I.sk t.1) f.1 f.2.1 f.2.2 ∧ f.1 ∉ t.2.2)))
    _ (fun _ => by simp))
  unfold registeredIssuerGameTrace
  simp only [bind_assoc, pure_bind]

/-- T5's game advantage is exactly the selected scalar's equality to the
challenger issuer secret on the same complete evidence trace. -/
theorem registeredIssuerKeyer_advantage (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    adv (keyExp I
      (registeredIssuerKeyer base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) =
    Pr{let t ← (registeredIssuerGameTrace base I v parsed req source schema choose pre
      wallet encode p S T U V)}[
      registeredIssuerKeyChoice base I v schema p S T U V valid check t.2.1 = I.sk t.1] := by
  unfold adv
  rw [registeredIssuerKeyer_game]
  refine Eq.trans ?_ (Socket.prEvent_bind_pure_congr
    (registeredIssuerGameTrace base I v parsed req source schema choose pre wallet encode p S T U V)
    (fun t => pure (decide
      (registeredIssuerKeyChoice base I v schema p S T U V valid check t.2.1 = I.sk t.1)))
    _ (fun _ => by simp))
  unfold registeredIssuerGameTrace
  simp only [bind_assoc, pure_bind]

/-- Successful registered evidence retains the very issued records and
registry from its native issuer context. -/
theorem registeredEvidence_issuerHistory (p : Profile)
    (ctx : PublicPrefix schema I.PK BlsG1 State honest controlled)
    (n : Nonce) (reads : List PrefixHashRead) (rows : List Row) (e : E)
    (he : registeredEvidence base I schema p ctx n reads rows = some e) :
    RegisteredIssuer.successfulVectors e.original.registry schema e.original.issued =
      RegisteredIssuer.successfulVectors ctx.registry schema ctx.issued := by
  unfold registeredEvidence at he
  cases h : rows.getLast? with
  | none => simp [h] at he
  | some last =>
    simp [h] at he
    cases he
    rfl

/-- On every successful fixed-key evidence output, the challenger's signing
history is exactly the original issuer's successful-vector list. -/
theorem registeredIssuerGameEvidenceForKeys_history
    (keys : Fin honest → EnrollmentSecret) (k : I.K) (p : Profile)
    (S T U V : Nat) (out : Option E × List (Fin L → BLSScalar))
    (seen : out ∈ support (registeredIssuerGameEvidenceForKeys base I v parsed req source
      schema choose pre wallet encode keys k p S T U V))
    (e : E) (success : out.1 = some e) :
    out.2 = RegisteredIssuer.successfulVectors e.original.registry schema e.original.issued := by
  unfold registeredIssuerGameEvidenceForKeys at seen
  rw [mem_support_bind_iff] at seen
  obtain ⟨pref,prefSeen,suffixSeen⟩ := seen
  have hist := registeredLiveGame_history base I schema choose pre
    (honestPublicKey ∘ keys) k pref prefSeen
  cases h : pref.1.1 with
  | none => simp [h] at suffixSeen; cases suffixSeen; simp [h] at success
  | some ctx =>
    simp only [h, mem_support_bind_iff] at suffixSeen
    obtain ⟨n,_,afterNonce⟩ := suffixSeen
    obtain ⟨rows,_,endSeen⟩ := afterNonce
    simp only [support_pure, Set.mem_singleton_iff] at endSeen
    subst out
    have he : registeredEvidence base I schema p ctx n pref.1.2.2 rows = some e :=
      success
    have hctx := registeredEvidence_issuerHistory base I schema p ctx n pref.1.2.2 rows e he
    simpa only [h, ← hctx] using hist


/-- The full public-key adversary also preserves the issuer's successful
signing log on every successful evidence output. -/
theorem registeredIssuerGameEvidenceAt_history (k : I.K) (p : Profile)
    (S T U V : Nat) (out : Option E × List (Fin L → BLSScalar))
    (seen : out ∈ support ((simulateQ (signImpl I k)
      (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre wallet encode
        (I.pk k) p S T U V)).run []))
    (e : E) (success : out.1 = some e) :
    out.2 = RegisteredIssuer.successfulVectors e.original.registry schema e.original.issued := by
  rw [registeredIssuerGameEvidenceAt_run_forKeys base I v parsed req source schema
    choose pre wallet encode k p S T U V, mem_support_bind_iff] at seen
  obtain ⟨keys,_,rest⟩ := seen
  exact registeredIssuerGameEvidenceForKeys_history base I v parsed req source schema
    choose pre wallet encode keys k p S T U V out rest e success

/-- In the complete issuer game trace, a successful evidence object's
original issuance list is exactly the challenger signlog. -/
theorem registeredIssuerGameTrace_history (p : Profile) (S T U V : Nat)
    (t : I.K × (Option E × List (Fin L → BLSScalar)))
    (seen : t ∈ support (registeredIssuerGameTrace base I v parsed req source schema
      choose pre wallet encode p S T U V))
    (e : E) (success : t.2.1 = some e) :
    t.2.2 = RegisteredIssuer.successfulVectors e.original.registry schema e.original.issued := by
  unfold registeredIssuerGameTrace at seen
  rw [mem_support_bind_iff] at seen
  obtain ⟨k,_,afterKey⟩ := seen
  rw [mem_support_bind_iff] at afterKey
  obtain ⟨out,outSeen,last⟩ := afterKey
  simp only [support_pure, Set.mem_singleton_iff] at last
  subst t
  exact registeredIssuerGameEvidenceAt_history base I v parsed req source schema choose pre
    wallet encode k p S T U V out outSeen e success


/-- A reached selected row supplies both exact T4/T5 extractor outputs, and
its byte original carries precisely the challenger signing history. -/
theorem registeredIssuerGameTrace_selected (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (t : I.K × (Option E × List (Fin L → BLSScalar)))
    (seen : t ∈ support (registeredIssuerGameTrace base I v parsed req source schema
      choose pre wallet encode p S T U V))
    (e : E) (success : t.2.1 = some e)
    (z : PickedRows Row p limbs S T U V) (a : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a) :
    registeredIssuerForgeChoice base I v schema p S T U V valid check t.2.1 =
      unexplainedForgeOutput base I v p S T U V z a ∧
    registeredIssuerKeyChoice base I v schema p S T U V valid check t.2.1 =
      unexplainedKeyOutput base I v p S T U V z a ∧
    t.2.2 = RegisteredIssuer.successfulVectors
      (byteOriginal (fun n => (encode n).val) e.original).registry schema
      (byteOriginal (fun n => (encode n).val) e.original).issued := by
  have outputs := registeredIssuerOutputs_selected base I v schema p S T U V
    valid check e z a picked parsedRow
  have hist := registeredIssuerGameTrace_history base I v parsed req source schema choose
    pre wallet encode p S T U V t seen e success
  constructor
  · simp [registeredIssuerForgeChoice,success,outputs]
  constructor
  · simp [registeredIssuerKeyChoice,success,outputs]
  · simpa only [byteOriginal] using hist


/-- A reached unissued-core branch wins the real T4 challenger game with the
selected extractor triple and the original's exact successful issuance log. -/
theorem registeredIssuerGameTrace_forgeWin (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (t : I.K × (Option E × List (Fin L → BLSScalar)))
    (seen : t ∈ support (registeredIssuerGameTrace base I v parsed req source schema
      choose pre wallet encode p S T U V))
    (e : E) (success : t.2.1 = some e)
    (z : PickedRows Row p limbs S T U V) (a bbs : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (accepted : RetainedAcceptance BlsG1 L limbs)
    (domain : (byteOriginal (fun n => (encode n).val) e.original).issuerDomain =
      I.dom (I.pk t.1))
    (domains : ∀ row ∈ (byteOriginal (fun n => (encode n).val) e.original).issued,
      row.record.domain =
        (byteOriginal (fun n => (encode n).val) e.original).issuerDomain)
    (bad : ∃ ops m A e₀, bbsExtract base.pedersen v a ((v.scalar 0).proof bbs.output) =
      .sig ops m A e₀ ∧
      UnissuedCoreForgery v.core.sg (I.sk t.1)
        (byteOriginal (fun n => (encode n).val) e.original) accepted m A e₀) :
    let f := registeredIssuerForgeChoice base I v schema p S T U V valid check t.2.1
    SigEq v.core.sg (I.dom (I.pk t.1)) (I.sk t.1) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ t.2.2 := by
  dsimp only
  obtain ⟨hf,_,hhist⟩ := registeredIssuerGameTrace_selected base I v parsed req source
    schema choose pre wallet encode p S T U V valid check t seen e success z a picked parsedRow
  have win := unexplainedForgeOutput_wins base I v schema p S T U V
    (byteOriginal (fun n => (encode n).val) e.original) accepted t.1 z a bbs hbb
    domain domains bad
  dsimp only at win
  rw [hf,hhist]
  exact win

/-- A reached issuer-key exposure branch wins the real T5 challenger game
with the selected extractor scalar. -/
theorem registeredIssuerGameTrace_keyWin (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (t : I.K × (Option E × List (Fin L → BLSScalar)))
    (seen : t ∈ support (registeredIssuerGameTrace base I v parsed req source schema
      choose pre wallet encode p S T U V))
    (e : E) (success : t.2.1 = some e)
    (z : PickedRows Row p limbs S T U V) (a bbs : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (bad : IssuerKeyExposure base.pedersen v t.1 a ((v.scalar 0).proof bbs.output)) :
    registeredIssuerKeyChoice base I v schema p S T U V valid check t.2.1 = I.sk t.1 := by
  obtain ⟨_,hk,_⟩ := registeredIssuerGameTrace_selected base I v parsed req source
    schema choose pre wallet encode p S T U V valid check t seen e success z a picked parsedRow
  rw [hk]
  exact unexplainedKeyOutput_wins base I v p S T U V t.1 z a bbs hbb bad


end DeviceBinding.AnonymousEnrollment.Search
