-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativeShakeLoss
import DeviceBinding.AnonymousSearchShakeCompletion
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser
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

def scheduledShakeRows (F : ShakeInputs limbs S T U V → Row) (d : DigestWords) (xs : Fin S → Prefix128) :=
  evalCollect (fun j => F (d,xs,j)) (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
    (passCount p limbs S T U V) 0 []

/-- A common physical native family can be sampled before the unused SHAKE
cells and before the independent replacement words. For every supplied
word vector this reproduces the actual ordered list of native registered
rows, including every logical device signature. -/
theorem nativeShakeRun_coupling (H : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (client : OracleComp (WalletClient honest) ByteArray) (initial : LocalShakeCache) (logs : Logs honest) :
    let P := registeredRow base I v parsed req source p pk nonce client
    let prior := initial ∘ ShakeProjection.address
    ∃ (addrs : List (Key honest)) (foot : Cache honest → Finset ByteArray), ∀ xs : Fin S → Prefix128,
      (do let s ← Signing.Table.prefill (draw keys) addrs (fun _ => none)
          let ext ← $ᵗ (↥(foot s) → Prefix128)
          let F ← fixedTape.eagerTable (shakePhaseRun base.transfer.reps H (outsideWithPrior initial (foot s) ext)
            (fun k => (s k).getD none) (limbs := limbs) (S := S) (T := T) (U := U) (V := V) P)
          (fun d => scheduledShakeRows base p F (filled prior d) xs) <$> drawWords) =ᵈ
      ((fun z => z.1.1.1) <$> MultiUser.DigestSigning.fixedRun H keys (compiled
        (registeredRows base I v parsed req source p pk nonce client S T U V xs initial) (fun _ => none)) logs) := by
  intro P prior
  let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
  let count := passCount p limbs S T U V
  let jobs (xs : Fin S → Prefix128) (j : Ix) := phase xs j
  let views xs (j : Ix) := ((jobs xs j).fixed H base.transfer.reps,(jobs xs j).wallet P)
  let registered (xs : Fin S → Prefix128) := registeredRows base I v parsed req source p pk nonce client S T U V xs initial
  obtain ⟨addrs,law⟩ := compiled_resolvedFamily (fun _ : Fin S → Prefix128 => H) keys registered (fun _ => logs)
  let raw (s : Cache honest) (xs : Fin S → Prefix128) := openCollect H (fun k => (s k).getD none)
    (fun j rows => views xs (pick j rows)) count 0 [] fixedTape.empty
  choose foot footLaw using fun s => nativeShakeCompletion (raw s) initial
  refine ⟨addrs,foot,fun xs => ?_⟩
  have signedLaw := (law xs).map Prod.fst
  simp only [map_bind,Functor.map_map] at signedLaw
  refine EvalDistEq.trans ?_ signedLaw
  apply _root_.EvalDistEq.bind_right
  intro s
  let tab := fun k => (s k).getD none
  let run (ext : ↥(foot s) → Prefix128) :=
    shakePhaseRun base.transfer.reps H (outsideWithPrior initial (foot s) ext) tab (limbs := limbs) (S := S) (T := T) (U := U) (V := V) P
  have measured : (Prod.fst <$> simulateQ (resolved H tab) (registered xs)) =
      Prod.fst <$> Signing.Table.run (fun _ => $ᵗ Prefix128) (raw s xs) initial := by
    change (Prod.fst <$> simulateQ (resolved H tab) (allPasses base.transfer.reps P
      (fun j rows => jobs xs (pick j rows)) count 0 [] fixedTape.empty initial)) = _
    rw [allPasses_resolved,walletCollect_open]
    simp only [Signing.Table.run,Functor.map_map]
    rfl
  change _ =ᵈ (Prod.fst <$> simulateQ (resolved H tab) (registered xs))
  rw [measured]
  have shakeLaw := (footLaw s xs).map Prod.fst
  simp only [map_bind] at shakeLaw
  refine EvalDistEq.trans ?_ shakeLaw
  apply _root_.EvalDistEq.bind_right
  intro ext
  have swap := OracleComp.EvalDistEq.bind_bind_swap (fixedTape.eagerTable (run ext)) drawWords
    (fun F d => (pure (scheduledShakeRows base p F (filled prior d) xs) : ProbComp (List Row)))
  simp only [bind_pure_comp] at swap
  refine EvalDistEq.trans swap ?_
  apply _root_.EvalDistEq.bind_right
  intro d
  let sh := joinedShake (outsideWithPrior initial (foot s) ext) (filled prior d)
  let embed : Ix → ShakeInputs limbs S T U V := fun j => (filled prior d,xs,j)
  have reduced := (EagerRestrict.eagerTable_comp (run ext) embed).map (fun F => evalCollect F pick count 0 [])
  have eager := openCollect_eager H sh tab (views xs) pick count
  refine EvalDistEq.trans ?_ eager.symm
  simpa only [Functor.map_map,Function.comp_def,embed,scheduledShakeRows,pick,count,run,views,shakePhaseRun,jobs,sh] using reduced

private theorem average {X D F E : Type} (families : ProbComp F) (ds : ProbComp D) (xs : ProbComp X)
    (emit : F → D → X → E) (actual : X → ProbComp E)
    (law : ∀ x, (families >>= fun f => (fun d => emit f d x) <$> ds) =ᵈ actual x) :
    (xs >>= actual) =ᵈ (families >>= fun f => ds >>= fun d => (fun x => emit f d x) <$> xs) := by
  refine EvalDistEq.trans (_root_.EvalDistEq.bind_right xs fun x => (law x).symm) ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap xs families (fun x f => (fun d => emit f d x) <$> ds)).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro f
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact OracleComp.EvalDistEq.bind_bind_swap xs ds (fun x d => pure (emit f d x))

/-- The measured native SHAKE loss on the actual registered schedule,
averaged over all physical signing responses, the reused private wallet
tape, all public SHAKE reads missing in the initial cache, and the proposed
SHAKE words. H is any fixed physical SHA table, including the actual
partner-conditioned table used for the other three kinds of sibling. -/
theorem registeredRun_shakeMiss (H : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (client : OracleComp (WalletClient honest) ByteArray) (initial : LocalShakeCache) (logs : Logs honest)
    (q h : Nat) (budget : IsQueryBoundP (registeredRow base I v parsed req source p pk nonce client) asksShake q) :
    let prior := initial ∘ ShakeProjection.address
    let actual := fun xs : Fin S → Prefix128 => (fun z => z.1.1.1) <$> MultiUser.DigestSigning.fixedRun H keys (compiled
      (registeredRows base I v parsed req source p pk nonce client S T U V xs initial) (fun _ => none)) logs
    Pr{let rows ← (($ᵗ (Fin S → Prefix128)) >>= actual)}[rowsShakeLoss base p fits check prior rows S T U V] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) + searchTail (Fintype.card Prefix128) h S := by
  intro prior actual
  let P := registeredRow base I v parsed req source p pk nonce client
  obtain ⟨addrs,foot,law⟩ := nativeShakeRun_coupling base I v parsed req source p pk nonce
    (S := S) (T := T) (U := U) (V := V) H keys client initial logs
  let families := do
    let s ← Signing.Table.prefill (draw keys) addrs (fun _ => none)
    let e ← $ᵗ (↥(foot s) → Prefix128)
    fixedTape.eagerTable (shakePhaseRun base.transfer.reps H (outsideWithPrior initial (foot s) e)
      (fun k => (s k).getD none) (limbs := limbs) (S := S) (T := T) (U := U) (V := V) P)
  let emit := fun (F : ShakeInputs limbs S T U V → Row) (d : DigestWords) (xs : Fin S → Prefix128) => scheduledShakeRows base p F (filled prior d) xs
  have per (xs : Fin S → Prefix128) : (families >>= fun F => (fun d => emit F d xs) <$> drawWords) =ᵈ actual xs := by
    unfold families
    simpa only [bind_assoc,emit] using law xs
  have swap := average families drawWords ($ᵗ (Fin S → Prefix128)) emit actual per
  rw [swap.prEvent_eq]
  unfold families
  simp only [bind_assoc]
  apply prEvent_bind_le_of_forall_le
  intro s
  apply prEvent_bind_le_of_forall_le
  intro e
  apply prEvent_bind_le_of_forall_le_of_support
  intro F hf
  have bound := nativeShakeFamily_miss base I v parsed req source p pk nonce fits check H (outsideWithPrior initial (foot s) e)
    (fun k => (s k).getD none) client F prior q h budget hf
  have reduction : (drawWords >>= fun d => (fun xs => emit F d xs) <$> ($ᵗ (Fin S → Prefix128))) =
      (fun z : DigestWords × (Fin S → Prefix128) => emit F z.1 z.2) <$> (drawWords >>= fun d => Prod.mk d <$> ($ᵗ (Fin S → Prefix128))) := by
    simp only [map_bind,Functor.map_map]
  rw [reduction,prEvent_map]
  exact bound

end DeviceBinding.AnonymousEnrollment.Search
