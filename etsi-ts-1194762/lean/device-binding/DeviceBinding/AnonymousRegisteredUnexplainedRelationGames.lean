-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedReductions
import DeviceBinding.AnonymousOpeningAddressSeparation
import DeviceBinding.AnonymousRegisteredFailureSplit

/-! Public relation-game outputs from the exact selected registered evidence. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (schema : Schema L base.transfer.bx limbs) (p : Profile) (S T U V : Nat)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The selected finite T7/T8 extraction uses its table only at the
original selected inner message, including the missing-row/default branches. -/
theorem unexplainedOpeningOutputs_congr_inner
    (valid : base.transfer.Valid)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (f g : ByteArray → BindingDigest) (GT HT : TomPoint)
    (z : PickedRows Row p limbs S T U V) (a : Obs)
    (same : f (innerMessage base.pedersen v a.output) =
      g (innerMessage base.pedersen v a.output)) :
    unexplainedOpeningOutputs base I v schema p S T U V valid orig f GT HT z a =
      unexplainedOpeningOutputs base I v schema p S T U V valid orig g GT HT z a := by
  cases hs : z.shake.bind (fun leg => leg.2.1.parsed) with
  | none => simp [unexplainedOpeningOutputs,hs]
  | some b =>
    cases hp : pickedBbsProof base I v p S T U V z with
    | none => simp [unexplainedOpeningOutputs,hs,hp]
    | some proof =>
      cases he : bbsExtract base.pedersen v a proof with
      | key e => simp [unexplainedOpeningOutputs,hs,hp,he]
      | genRel m => simp [unexplainedOpeningOutputs,hs,hp,he]
      | sig ops m A e =>
        cases hr : firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m with
        | none => simp [unexplainedOpeningOutputs,hs,hp,he,hr]
        | some row =>
          have h := selectedOpeningRelations_congr_inner (profile := p) base.pedersen v
            f g GT HT valid (pickedViews base p a b z) row.record.publicKey
            (selectedCoreOpenings base.pedersen v (.sig ops m A e)) same
          simpa [unexplainedOpeningOutputs,hs,hp,he,hr] using h


/-- Pure public outputs for the three relation games. The opening scan uses
the original parsed digest as a constant table, so it needs no hidden SHA
world or issuer secret to run. -/
noncomputable def unexplainedRelationOutputs (encode : Nonce → AnnexVerifierNonce)
    (valid : base.transfer.Valid) (GT HT : TomPoint) (check : Obs → Bool)
    (e : E) : List BLSScalar × List TomScalar × List BLSScalar :=
  match pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows with
  | none => ([],[],[])
  | some z =>
    match z.original.1.parsed with
    | none => ([],[],[])
    | some a =>
      let opening := unexplainedOpeningOutputs base I v schema p S T U V valid
        (byteOriginal (fun n => (encode n).val) e.original) (fun _ => a.inner)
        GT HT z a
      (unexplainedGenOutput base I v p S T U V z a,
        opening.1,List.replicate (L+2) 0 ++ opening.2)

/-- The selected public relation outputs retain the exact picked row and
original parsed observation. -/
theorem unexplainedRelationOutputs_selected (encode : Nonce → AnnexVerifierNonce)
    (valid : base.transfer.Valid) (GT HT : TomPoint) (check : Obs → Bool)
    (e : E) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsed : z.original.1.parsed = some a) :
    unexplainedRelationOutputs base I v schema p S T U V encode valid GT HT check e =
      (unexplainedGenOutput base I v p S T U V z a,
        (unexplainedOpeningOutputs base I v schema p S T U V valid
          (byteOriginal (fun n => (encode n).val) e.original) (fun _ => a.inner)
          GT HT z a).1,
        List.replicate (L+2) 0 ++
          (unexplainedOpeningOutputs base I v schema p S T U V valid
            (byteOriginal (fun n => (encode n).val) e.original) (fun _ => a.inner)
            GT HT z a).2) := by
  simp [unexplainedRelationOutputs,picked,parsed]

/-- A one-address digest equality transfers both T7/T8 vectors from the
private fixed table to the public parsed-digest postprocessor. -/
theorem unexplainedRelationOutputs_openingAt (encode : Nonce → AnnexVerifierNonce)
    (valid : base.transfer.Valid) (GT HT : TomPoint) (check : Obs → Bool)
    (e : E) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (outside : ByteArray → BindingDigest)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsed : z.original.1.parsed = some a)
    (digest : outside (innerMessage base.pedersen v a.output) = a.inner) :
    let pubOut := unexplainedRelationOutputs base I v schema p S T U V encode valid GT HT check e
    let actual := unexplainedOpeningOutputs base I v schema p S T U V valid
      (byteOriginal (fun n => (encode n).val) e.original) outside GT HT z a
    pubOut.2.1 = actual.1 ∧ pubOut.2.2 = List.replicate (L+2) 0 ++ actual.2 := by
  intro pubOut actual
  have selected := unexplainedRelationOutputs_selected base I v schema p S T U V
    encode valid GT HT check e z a picked parsed
  have same := unexplainedOpeningOutputs_congr_inner base I v schema p S T U V valid
    (byteOriginal (fun n => (encode n).val) e.original) outside (fun _ => a.inner)
    GT HT z a digest
  simp only [pubOut,selected]
  constructor <;> simp only [← same, actual]


variable [SampleableType Nonce]
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
variable (valid : base.transfer.Valid) (GT HT : TomPoint) (check : Obs → Bool)

/-- The adversary postprocessor sees the actual public evidence and no SHA
table, issuer secret, or honest signing secret. -/
noncomputable def registeredRelationOutput (valid : base.transfer.Valid) (GT HT : TomPoint)
    (check : Obs → Bool) (out : Option E × Logs honest) :
    List BLSScalar × List TomScalar × List BLSScalar :=
  match out.1 with
  | none => ([],[],[])
  | some e => unexplainedRelationOutputs base I v schema p S T U V encode valid GT HT check e

/-- On a selected reached row, all three public vectors are the exact
T6/T7/T8 extractor outputs; T7/T8 need only the selected inner digest. -/
theorem registeredRelationOutput_selected (valid : base.transfer.Valid)
    (GT HT : TomPoint) (check : Obs → Bool) (e : E)
    (hist : Logs honest) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (outside : ByteArray → BindingDigest)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (digest : outside (innerMessage base.pedersen v a.output) = a.inner) :
    let pubOut := registeredRelationOutput base I v schema p S T U V encode valid GT HT check
      (some e,hist)
    let actual := unexplainedOpeningOutputs base I v schema p S T U V valid
      (byteOriginal (fun n => (encode n).val) e.original) outside GT HT z a
    pubOut.1 = unexplainedGenOutput base I v p S T U V z a ∧
      pubOut.2.1 = actual.1 ∧
      pubOut.2.2 = List.replicate (L+2) 0 ++ actual.2 := by
  intro pubOut actual
  have selected := unexplainedRelationOutputs_selected base I v schema p S T U V
    encode valid GT HT check e z a picked parsedRow
  have opening := unexplainedRelationOutputs_openingAt base I v schema p S T U V
    encode valid GT HT check e z a outside picked parsedRow digest
  dsimp only [pubOut, registeredRelationOutput]
  constructor
  · simp only [selected]
  · simpa only [actual] using opening

/-- The selected T6/T7/T8 branches of a concrete picked break are
wins for the public postprocessor on that same evidence. The other cases
remain the frozen issuer and selected-collision alternatives. -/
theorem pickedBreak_publicRelationGames (valid : base.transfer.Valid)
    (GT HT : TomPoint) (check : Obs → Bool) (e : E)
    (hist : Logs honest) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (outside table : ByteArray → BindingDigest)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (digest : outside (innerMessage base.pedersen v a.output) = a.inner)
    (domain : (byteOriginal (fun n => (encode n).val) e.original).issuerDomain = I.dom (I.pk k))
    (domains : ∀ row ∈ (byteOriginal (fun n => (encode n).val) e.original).issued,
      row.record.domain = (byteOriginal (fun n => (encode n).val) e.original).issuerDomain)
    (bad : PickedBreak base I v parsed schema p valid S T U V
      (byteOriginal (fun n => (encode n).val) e.original) accepted k z a outside table GT HT) :
    let orig := byteOriginal (fun n => (encode n).val) e.original
    let f := unexplainedForgeOutput base I v p S T U V z a
    let pubOut := registeredRelationOutput base I v schema p S T U V encode valid GT HT check
      (some e,hist)
    (SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
    unexplainedKeyOutput base I v p S T U V z a = I.sk k ∨
    IsGenRel (allGens v.core.sg base.pedersen) pubOut.1 ∨
    IsGenRel [GT,HT] pubOut.2.1 ∨
    IsGenRel (allGens v.core.sg base.pedersen) pubOut.2.2 ∨
    selectedCollision base.pedersen v (scheduledRound p) table parsed
      (pickedViews base p a ((z.shake.bind fun leg => leg.2.1.parsed).getD a) z) ∨
    collideAt table (bbsB0Address base.pedersen v
      ((z.bbs.bind fun leg => leg.2.1.parsed).getD a)) (bbsB0Address base.pedersen v a) := by
  dsimp only
  have hpub := registeredRelationOutput_selected base I v schema p S T U V encode
    valid GT HT check e hist z a outside picked parsedRow digest
  dsimp only at hpub
  obtain ⟨hg,ht,hp⟩ := hpub
  have cases := pickedBreak_concreteGames base I v schema p S T U V parsed
    (byteOriginal (fun n => (encode n).val) e.original) accepted k z a outside table
    GT HT valid v.core.sg rfl domain domains bad
  dsimp only at cases
  rcases cases with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by simpa only [hg] using h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [ht] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [hp] using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- T6 is the relation adversary that runs the actual registered evidence
producer once and submits its selected public BBS-generator vector. -/
noncomputable def registeredGenRelater (valid : base.transfer.Valid) (GT HT : TomPoint)
    (check : Obs → Bool) : ProbComp (List BLSScalar) :=
  (fun out => (registeredRelationOutput base I v schema p S T U V encode valid GT HT check out).1) <$>
    registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V

/-- T7 submits the public finite Tom opening-relation scan. -/
noncomputable def registeredTomRelater (valid : base.transfer.Valid) (GT HT : TomPoint)
    (check : Obs → Bool) : ProbComp (List TomScalar) :=
  (fun out => (registeredRelationOutput base I v schema p S T U V encode valid GT HT check out).2.1) <$>
    registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V

/-- T8 submits the public finite Pedersen relation padded with zero BBS
coefficients to match the complete fixed generator list. -/
noncomputable def registeredPedersenRelater (valid : base.transfer.Valid) (GT HT : TomPoint)
    (check : Obs → Bool) : ProbComp (List BLSScalar) :=
  (fun out => (registeredRelationOutput base I v schema p S T U V encode valid GT HT check out).2.2) <$>
    registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V

private theorem relationGame_output {F G X : Type} [Field F] [AddCommGroup G] [Module F G]
    (gens : List G) (draw : ProbComp X) (out : X → List F) :
    adv (relExp gens (out <$> draw)) = Pr{let x ← draw}[IsGenRel gens (out x)] := by
  classical
  unfold adv relExp
  rw [bind_map_left]
  exact Socket.prEvent_bind_pure_congr _ _ _ (fun _ => rfl)

/-- The T6 game probability is exactly the selected output relation event
on the same registered evidence distribution. -/
theorem registeredGenRelater_advantage (check : Obs → Bool) :
    adv (relExp (allGens v.core.sg base.pedersen)
      (registeredGenRelater base I v schema p S T U V parsed req source choose pre wallet encode valid GT HT check)) =
    Pr{let out ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[IsGenRel (allGens v.core.sg base.pedersen)
        (registeredRelationOutput base I v schema p S T U V encode valid GT HT check out).1] := by
  exact relationGame_output (F := BLSScalar) (G := BlsG1) _ _ _

/-- The T7 game probability is the selected Tom relation event. -/
theorem registeredTomRelater_advantage (check : Obs → Bool) :
    adv (relExp [GT,HT]
      (registeredTomRelater base I v schema p S T U V parsed req source choose pre wallet encode valid GT HT check)) =
    Pr{let out ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[IsGenRel [GT,HT]
        (registeredRelationOutput base I v schema p S T U V encode valid GT HT check out).2.1] := by
  exact relationGame_output (F := TomScalar) (G := TomPoint) _ _ _

/-- The T8 game probability is the selected padded Pedersen relation event. -/
theorem registeredPedersenRelater_advantage (check : Obs → Bool) :
    adv (relExp (allGens v.core.sg base.pedersen)
      (registeredPedersenRelater base I v schema p S T U V parsed req source choose pre wallet encode valid GT HT check)) =
    Pr{let out ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[IsGenRel (allGens v.core.sg base.pedersen)
        (registeredRelationOutput base I v schema p S T U V encode valid GT HT check out).2.2] := by
  exact relationGame_output (F := BLSScalar) (G := BlsG1) _ _ _

end DeviceBinding.AnonymousEnrollment.Search
