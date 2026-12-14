-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointHistory
import DeviceBinding.AnonymousRegisteredIssuerEventBound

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


/-- The selected session's evidence, still keyed to the actual sampled
issuer secret. The incoming table may already contain the provisioning
reads, and is shared by issuance, local verification and the replay suffix. -/
noncomputable def keyed : ProbComp (Option (b.I.K × E)) :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre keys >>=
      registeredEvidenceAfterKeyed b.spec b.I b.v b.parsed b.req b.source b.schema b.wallet
        b.encode keys p S T U V) initial

theorem keyed_project :
    Option.map Prod.snd <$> keyed b p S T U V keys initial =
      Prod.fst <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (MultiUser.run keys (play b p S T U V Pub) (fun _ => [])) initial := by
  let start := registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys
  have law : Option.map Prod.snd <$>
      (start >>= registeredEvidenceAfterKeyed b.spec b.I b.v b.parsed b.req b.source b.schema b.wallet
        b.encode keys p S T U V) =
      Prod.fst <$> MultiUser.run keys (play b p S T U V Pub) (fun _ => []) := by
    unfold play
    rw [registeredReplay_evidence_raw,map_bind,
        ←registeredSearchSetupRawKeyed_project b.spec b.I b.schema b.choose b.pre keys,bind_map_left]
    apply bind_congr
    intro st
    exact registeredEvidenceAfterKeyed_project b.spec b.I b.v b.parsed b.req b.source b.schema
      b.wallet b.encode keys p S T U V st
  have eq := congrArg (fun P => Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial) law
  simpa only [keyed,start,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map,
    Function.comp_def] using eq

omit [SampleableType Nonce] in
/-- The only interaction with the signing challenger. The four provisioning
reads are already in the public cache. Refusals are left intact. -/
noncomputable def forward (pk : b.I.PK) : OracleComp GP Shot :=
  (simulateQ (RegisteredIssuer.recordIssuerLabeledLive (G1 := BlsG1) (L := L) (replayAddress 0))
    (RegisteredIssuer.publicPrefixForwardRaw b.I b.schema b.choose b.pre Pub pk)).run
      ((initial,fun _ => none),[])

noncomputable def following (x : Shot) : ProbComp (Option E) :=
  match x.1 with
  | none => pure none
  | some ctx => do
    let n ← ($ᵗ Nonce)
    let rows ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows b.spec b.I b.v b.parsed b.req b.source keys p ctx.issuerKey
       (b.encode n).val (b.wallet ctx.walletState n) S T U V x.2.1.2 (fun _ => [])) x.2.1.1
    pure (registeredEvidence b.spec b.I b.schema p ctx n x.2.2 rows)

noncomputable def produce (pk : b.I.PK) : OracleComp GP (Option E) :=
  forward b keys initial pk >>= fun x => liftComp (following b p S T U V keys x) GP

noncomputable def trace : ProbComp Trace := do
  let k ← b.I.keyGen
  let r ← (simulateQ (signImpl b.I k) (produce b p S T U V keys initial (b.I.pk k))).run []
  pure (k,r)

local notation "Cap" => Option ((b.I.K × Ctx) × Nonce) × List PrefixHashRead

private theorem start_game :
    runPublic (registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys)
      initial =ᵈ
    ((fun (z : ((Cap × SharedShaXmd.Cache) × LocalShakeCache)) =>
      (((z.1.1,z.2),(fun _ => [] : Logs honest)),z.1.2)) <$>
      (do let k ← b.I.keyGen
          let z ← (fun (z : Shot × Log) =>
            ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
            (simulateQ (signImpl b.I k) (forward b keys initial (b.I.pk k))).run []
          registeredKeyedNonceFinish b.spec b.I b.schema (Nonce := Nonce) k z)) := by
  let unwind : (((Cap × Logs honest) × SharedShaXmd.Cache) × LocalShakeCache) →
      (((Cap × LocalShakeCache) × Logs honest) × SharedShaXmd.Cache) :=
    fun t => (((t.1.1.1,t.2),t.1.1.2),t.1.2)
  have lh := translatedMixed_live (replayAddress 0) keys
    (registeredSetupKeyedRecorded b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) Pub)
    (fun _ => []) initial (fun _ => none)
  refine EvalDistEq.trans ?_ ((registeredSetupKeyed_labeled_signGame b.spec b.I b.schema
    b.choose b.pre (Nonce := Nonce) Pub (replayAddress 0) initial (fun _ => none)).map
      (fun z => (((z.1.1,z.2),(fun _ => [] : Logs honest)),z.1.2)))
  have mapped := congrArg (fun P => unwind <$> P) lh
  simp [unwind,Functor.map_map,Function.comp_def,Prod.mk.eta] at mapped
  rw [show runPublic (registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre
    (Nonce := Nonce) keys) initial = _ from mapped]
  exact EvalDistEq.rfl

theorem keyed_trace :
    keyed b p S T U V keys initial =ᵈ
      (fun t => t.2.1.map (Prod.mk t.1)) <$> trace b p S T U V keys initial := by
  let tail := registeredEvidenceAfterKeyed (controlled := controlled) b.spec b.I b.v b.parsed b.req b.source b.schema
    b.wallet b.encode keys p S T U V
  change Prod.fst <$> runPublic (registeredSearchSetupRawKeyed b.spec b.I b.schema
    b.choose b.pre keys >>= tail) initial =ᵈ _
  rw [rawRun_bind,map_bind]
  refine ((start_game b keys initial).bind_left
    (fun st => Prod.fst <$> runPublic (tail st.1) st.2)).trans ?_
  simp only [trace,produce,map_bind,bind_map_left,bind_assoc,simulateQ_bind,StateT.run_bind,
    signImpl_liftComp,map_pure]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  intro x
  cases h : x.1.1 with
  | none => simp [following,registeredKeyedNonceFinish,tail,registeredEvidenceAfterKeyed,h,
    runPublic]
  | some ctx => simp [following,registeredKeyedNonceFinish,tail,registeredEvidenceAfterKeyed,h,
    Signing.Table.run,runPublic,Functor.map_map]

omit [SampleableType Nonce] in
private theorem forward_history (k : b.I.K) (z : Shot × Log)
    (seen : z ∈ support ((simulateQ (signImpl b.I k) (forward b keys initial (b.I.pk k))).run [])) :
    z.2 = match z.1.1 with
      | none => []
      | some ctx => RegisteredIssuer.successfulVectors ctx.registry b.schema ctx.issued := by
  let body := registeredIssuerBody b.spec b.I b.schema b.choose b.pre Pub k
  let P := simulateQ (labelMixedPort (replayAddress 0)) (recordPrefix body)
  let target := ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)
  have law := RegisteredIssuer.publicPrefixForwardRaw_labeledLive_joint b.I b.schema b.choose b.pre
    Pub k (replayAddress 0) initial (fun _ => none)
  change (fun (w : Shot × Log) => ((((w.1.1,w.2),w.1.2.2),w.1.2.1.1),w.1.2.1.2)) <$>
    (simulateQ (signImpl b.I k) (forward b keys initial (b.I.pk k))).run [] =
    evalMixed P initial (fun _ => none) at law
  have reached : target ∈ support (evalMixed P initial (fun _ => none)) := by
    rw [← law,support_map]
    exact ⟨z,seen,rfl⟩
  have staged : target.1 ∈ support ((simulateQ stageSHA P).run initial) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [evalMixed] using reached)
  have combined : target.1.1 ∈ support P := reached_of_simulateQ_run _ _ _ staged
  have raw : target.1.1 ∈ support (recordPrefix body) := reached_of_simulateQ _ _ combined
  have issued : (z.1.1,z.2) ∈ support body := by
    rw [← recordPrefix_forget body,support_map]
    exact ⟨target.1.1,raw,rfl⟩
  have hist := registeredIssuerBody_history b.spec b.I b.schema b.choose b.pre Pub k (z.1.1,z.2) issued
  cases h : z.1.1 <;> simpa only [h] using hist

theorem trace_history (z : Trace) (seen : z ∈ support (trace b p S T U V keys initial))
    (e : E) (ret : z.2.1 = some e) :
    z.2.2 = RegisteredIssuer.successfulVectors e.original.registry b.schema e.original.issued := by
  simp only [trace,produce,simulateQ_bind,StateT.run_bind,signImpl_liftComp,mem_support_bind_iff,
    support_map,support_pure,Set.mem_singleton_iff] at seen
  obtain ⟨k,_,u,⟨w,hw,⟨o,ho,rfl⟩⟩,rfl⟩ := seen
  have hist := forward_history b keys initial k w hw
  cases h : w.1.1 with
  | none => simp [following,h] at ho; subst o; cases ret
  | some ctx =>
    simp only [following,h,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
    obtain ⟨n,_,rows,_,rfl⟩ := ho
    have eq := registeredEvidence_issuerHistory b.spec b.I b.schema p ctx n w.1.2.2 rows e ret
    simpa only [h,←eq] using hist
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
