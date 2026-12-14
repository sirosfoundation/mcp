-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerCachedReports
import AnonymousIssuerPrefixLaw

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration

namespace IssuerBridge
variable {honest controlled : Nat} {Nonce State : Type} [SampleableType Nonce]
variable (b : Session L limbs N honest controlled Nonce State) (p : Profile) (S T U V : Nat)
variable (keys : Fin honest → EnrollmentSecret) (initial : SharedShaXmd.Cache)
local notation "E" => RegisteredEvidence b.schema b.spec b.I.PK Nonce honest controlled
local notation "Ctx" => PublicPrefix b.schema b.I.PK BlsG1 State honest controlled
local notation "GP" => unifSpec + SignSpec BLSScalar BlsG1 L
local notation "Pub" => (honestPublicKey ∘ keys)
local notation "Log" => List (Fin L → BLSScalar)
local notation "Shot" => (Option Ctx × ((SharedShaXmd.Cache × LocalShakeCache) × List PrefixHashRead))
local notation "Trace" => b.I.K × Option E × Log


set_option quotPrecheck false
local notation "Stage" => ((Option (Ctx × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "KStage" => ((Option ((b.I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "start" => registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys
local notation "ordinary" => registeredSearchSetupRaw b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys (fun _ => [])
local notation "flags" => (Option (b.I.K × E) × Bool × Bool × Bool)
local notation "choice" => (fun (_ : b.I.PK) (_ : ByteArray) => b.check)

local notation "R" => LayoutRow b.spec × WalletLog honest
local notation "native" => MultiUser.run keys (play b p S T U V Pub) (fun _ => [])
local notation "after" => registeredSearchAfter b.spec b.I b.v b.parsed b.req b.source b.schema
  b.wallet b.encode keys p S T U V
local notation "comparisons" => registeredComparisonList b.spec b.I b.v b.parsed b.schema
  (fun n => (b.encode n).val) p b.valid S T U V choice
local notation "label" => replayAddress 0


def augment (prior : List PrefixHashRead) (q : Option (b.I.K × E)) :=
  q.map (fun x => (x.1,{x.2 with preNonceReads := x.2.preNonceReads ++ prior}))

omit [SampleableType Nonce] in
theorem augment_keeps (prior : List PrefixHashRead) (q : Option (b.I.K × E)) :
    (unexpl b p S T U V (augment b prior q) ↔ unexpl b p S T U V q) ∧
    (ticket b p S T U V (augment b prior q) ↔ ticket b p S T U V q) := by
  cases q with
  | none => exact ⟨Iff.rfl,Iff.rfl⟩
  | some pair =>
    obtain ⟨k,e⟩ := pair
    constructor
    · simp only [unexpl,completedButUnexplained,augment,Option.map_some,Option.some.injEq]
      constructor <;> rintro ⟨e',h,complete,miss⟩ <;> subst e' <;> exact ⟨_,rfl,complete,miss⟩
    · exact Iff.rfl

omit [SampleableType Nonce] in
private theorem fixedProbe (H : ByteArray → BindingDigest) (prior : List PrefixHashRead)
    (st : KStage) :
    let ctx := forgetKeyStage b.spec b.I b.schema st
    let reads := st.1.1.2 ++ prior
    let getK := (st.1.1.1.map fun u => u.1.1)
    simulateQ (Signing.Table.fixed H) (probes b p S T U V keys prior st) =
      (fun rows =>
        let e := evidenceOfStageRows b.spec b.I b.schema p ctx rows
        (augment b prior (getK.bind fun k => e.map (Prod.mk k)),
        fixedPriorScore p limbs b.spec.transfer.reps reads (H ∘ label)
          (rows.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit (H ∘ label) (registeredFieldB0Pairs b.spec p S T U V rows),
        selectedAuditAt b.spec b.I b.v b.parsed b.schema b.encode p b.valid S T U V choice (H ∘ label) e)) <$>
        simulateQ (Signing.Table.fixed H) (after ctx) := by
  obtain ⟨⟨⟨_ | ⟨⟨k,ctx⟩,n⟩,reads⟩,sh⟩,logs⟩ := st
  · simp only [probes,registeredEvidenceKeyedSelectedReportAfter,registeredSearchAfter,
      forgetKeyStage,forgetKeyCaptured,Option.map_none,simulateQ_pure,map_pure]
    rfl
  · simp only [probes,registeredEvidenceKeyedSelectedReportAfter,registeredSearchAfter,
      forgetKeyStage,forgetKeyCaptured,Option.map_some,registeredSearchReport,registeredFieldB0Report,
      simulateQ_bind,simulateQ_map,readFieldB0Pairs_fixed,registeredPriorPinProbe_fixed,
      checkSelectedComparisons_fixed,map_pure,bind_pure_comp,Functor.map_map,id_eq]
    apply congrArg (fun f => f <$> _)
    funext rows
    simp only [registeredEvidence,evidenceOfStageRows]
    cases rows.getLast? <;> rfl

theorem table_map {A B : Type} (f : A → B) (P : OracleComp Raw A) (C : SharedShaXmd.Cache) :
    f <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) P C =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (f <$> P) C := by
  simp only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]

theorem report_keyed (prior : List PrefixHashRead) :
    Prod.fst <$> reported b p S T U V keys initial prior =ᵈ
      augment b prior <$> keyed b p S T U V keys initial := by
  unfold reported keyed
  rw [table_map,table_map]
  apply rawRun_law
  intro H
  simp only [simulateQ_map,simulateQ_bind,map_bind]
  apply EvalDistEq.bind_right
  intro st
  rw [fixedProbe]
  obtain ⟨⟨⟨_ | ⟨⟨k,ctx⟩,n⟩,reads⟩,sh⟩,logs⟩ := st
  · simp [registeredEvidenceAfterKeyed,registeredSearchAfter,forgetKeyStage,forgetKeyCaptured]
  · simp only [registeredEvidenceAfterKeyed,registeredSearchAfter,forgetKeyStage,forgetKeyCaptured,
      Option.map_some,simulateQ_map,Functor.map_map]
    exact EvalDistEq.rfl

noncomputable def both (prior : List PrefixHashRead) :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (ordinary >>= fun st => registeredSearchReport b.spec (after st) p S T U V (st.1.1.2 ++ prior)) initial

theorem report_both (prior : List PrefixHashRead) :
    (fun z => (z.2.1,z.2.2.1)) <$> reported b p S T U V keys initial prior =ᵈ
      Prod.snd <$> both b p S T U V keys initial prior := by
  unfold reported both
  rw [table_map,table_map,← registeredSearchSetupRawKeyed_project b.spec b.I b.schema b.choose b.pre keys,
    bind_map_left]
  apply rawRun_law
  intro H
  simp only [simulateQ_map,simulateQ_bind,map_bind]
  apply EvalDistEq.bind_right
  intro st
  rw [fixedProbe]
  simp only [registeredSearchReport,registeredFieldB0Report,simulateQ_bind,simulateQ_map,
    readFieldB0Pairs_fixed,registeredPriorPinProbe_fixed,map_pure,bind_pure_comp,Functor.map_map,id_eq]
  exact EvalDistEq.rfl

noncomputable def selected :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (native >>= fun q => checkSelectedComparisons (comparisons q.1)) initial

theorem report_selected (prior : List PrefixHashRead) :
    (fun z => z.2.2.2) <$> reported b p S T U V keys initial prior =ᵈ selected b p S T U V keys initial := by
  unfold reported selected play
  rw [table_map]
  apply rawRun_law
  intro H
  let next := fun (x : Option E) => checkSelectedComparisons (comparisons x)
  rw [←bind_map_left (g := next) (f := Prod.fst),registeredReplay_evidence_raw,
    ←registeredSearchSetupRawKeyed_project b.spec b.I b.schema b.choose b.pre keys,
    bind_map_left,bind_assoc]
  simp only [simulateQ_map,simulateQ_bind,map_bind]
  apply EvalDistEq.bind_right
  intro st
  rw [fixedProbe,registeredEvidenceAfter_rows]
  simp only [next,simulateQ_map,checkSelectedComparisons_fixed,bind_pure_comp,Functor.map_map]
  exact EvalDistEq.rfl
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
