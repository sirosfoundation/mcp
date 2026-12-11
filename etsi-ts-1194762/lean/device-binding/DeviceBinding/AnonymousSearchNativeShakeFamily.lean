-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativeShakePass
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

abbrev ShakeInputs (n S T U V : Nat) := DigestWords × (Fin S → Prefix128) × PhaseIndex n S T U V
local notation "Row" => LayoutRow base × WalletLog honest

/-- Expose the common native row family across all canonical SHAKE words,
candidate vectors and phases, with a single exterior public SHAKE table. -/
noncomputable def shakePhaseRun (reps : Nat) (H : ByteArray → BindingDigest) (ext : ByteArray → Prefix128)
    (tab : Key honest → Reply) (P : OracleComp (WalletClient honest) A) (z : ShakeInputs limbs S T U V) :=
  let job := phase z.2.1 z.2.2
  signedPass (H ∘ job.fixed H reps) tab (simulateQ (nativeAt (joinedShake ext z.1)) (job.wallet P))

private theorem fixedOriginal_read (H : ByteArray → BindingDigest) (ext : ByteArray → Prefix128)
    (tab : Key honest → Reply) (client : OracleComp (WalletClient honest) ByteArray) (tape : TapeState) (d : DigestWords) :
    let P := registeredRow base I v parsed req source p pk nonce client
    let response := signedPass H tab (simulateQ (nativeAt (joinedShake ext d)) P)
    let row := ((simulateQ (r := StateM TapeState) deterministicTape response).run tape).1
    ∃ wire, row.1 = registeredAt base I v parsed req source H (joinedShake ext d) p pk nonce wire := by
  intro P response row
  simp only [row,response,P,signedPass,← fixed_native,registered_fixed,Functor.map_map,simulateQ_map,StateT.run_map]
  exact ⟨_,rfl⟩

/-- For every genuinely supported joint physical family, all original and
SHAKE phase rows come from one bounded digest-oracle program. It uses the
actual signing digest on each message and the same private tape throughout.
The original's raw read and logical signing log are both retained. -/
theorem nativeShakeFamily (H : ByteArray → BindingDigest) (ext : ByteArray → Prefix128)
    (tab : Key honest → Reply) (client : OracleComp (WalletClient honest) ByteArray)
    (F : ShakeInputs limbs S T U V → Row) (q : Nat) :
    let P := registeredRow base I v parsed req source p pk nonce client
    let run := shakePhaseRun base.transfer.reps H ext tab (S := S) (T := T) (U := U) (V := V) (limbs := limbs) P
    let orig := fun d : DigestWords => F (d,fun _ => 0,.inl ())
    let sha := H ∘ replayAddress 0
    IsQueryBoundP P asksShake q → F ∈ support (fixedTape.eagerTable run) →
    ∃ R : OracleComp DigestShake Row, IsQueryBoundP R (fun _ => True) q ∧
      (∀ d, runAt R d = orig d) ∧ (∀ d, ∃ wire, (orig d).1 =
        registeredAt base I v parsed req source sha (joinedShake ext d) p pk nonce wire) ∧
      ∀ d xs, F (d,xs,.inl ()) = orig d ∧ ∀ k (i : Fin S),
        F (d,xs,.inr (.inl (k,i))) = orig (Function.update d k (xs i)) := by
  intro P run orig sha bound hf
  let ι : DigestWords → ShakeInputs limbs S T U V := fun d => (d,(fun _ => 0),.inl ())
  have sliced := EagerRestrict.eagerTable_comp run ι
  have admitted : F ∘ ι ∈ support (fixedTape.eagerTable (run ∘ ι)) := by
    rw [← support_eq_of_evalDistEq sliced,support_map]
    exact ⟨F,hf,rfl⟩
  have program (d : DigestWords) : run (ι d) = simulateQ (Signing.Table.fixed (cellsAt sha tab))
      (Search.openPass (answersAt sha (joinedShake ext d)) P) := signedPass_cellsAt sha (joinedShake ext d) tab P
  rw [show run ∘ ι = _ from funext program] at admitted
  obtain ⟨R,rank,same⟩ := supported_program (cellsAt sha tab) sha ext P (F ∘ ι) q bound admitted
  obtain ⟨w,physical⟩ := eagerTable_fixedEnvironment run F hf
  let tape : TapeState := (w,fixedTape.begin)
  let eval := fun (Q : ProbComp Row) => ((simulateQ (r := StateM TapeState) deterministicTape Q).run tape).1
  have row (z) : eval (run z) = F z := physical z
  refine ⟨R,rank,same,fun d => ?_,fun d xs => ⟨(row _).symm.trans (row (ι d)),fun k i => ?_⟩⟩
  · obtain ⟨wire,h⟩ := fixedOriginal_read base I v parsed req source p pk nonce sha ext tab client tape d
    exact ⟨wire,(congrArg Prod.fst (row (ι d))).symm.trans h⟩
  · have step : run (d,xs,.inr (.inl (k,i))) = run (ι (Function.update d k (xs i))) := by
      change signedPass sha tab (simulateQ (nativeAt (joinedShake ext d))
        (simulateQ (shakeStep (ShakeProjection.address k) (xs i)) P)) =
        signedPass sha tab (simulateQ (nativeAt (joinedShake ext (Function.update d k (xs i)))) P)
      rw [nativeAt_patched,joinedShake_update]
    exact ((row _).symm.trans (congrArg eval step)).trans (row _)

end DeviceBinding.AnonymousEnrollment.Search
