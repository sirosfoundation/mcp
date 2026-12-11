-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalSearchLoss
import DeviceBinding.AnonymousRegisteredSelectedHashBound

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {L limbs N S T U V honest : Nat}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Row" => LayoutRow base × WalletLog honest
variable (p : Profile) (fits : base.transfer.bc ≤ 256) (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)

variable (pk : I.PK) (nonce : ByteArray) (reads : List PrefixHashRead)
variable (keys : Fin honest → EnrollmentSecret) (client : OracleComp (WalletClient honest) ByteArray)
variable (shake : LocalShakeCache) (logs : Logs honest)

/-- Preserve every returned row and an ordinary postprocessing report under
one finite exterior. The report can contain several flags sharing the same
base table. Its computation may make adaptive public SHA reads. -/
theorem annotatedRows_withReport {B : Type} (initial : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (probe : List Row → OracleComp Raw B) (score : (ByteArray → BindingDigest) → List Row → B)
    (inside : ∀ rows, IsQueryBoundP (probe rows) (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0)
    (fixed : ∀ H rows, simulateQ (Signing.Table.fixed H) (probe rows) = pure (score (H ∘ replayAddress 0) rows)) :
    let P := registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs
    ∃ ks : Finset ByteArray, ((fun z => (z.2,score z.1 z.2)) <$>
      annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (P >>= fun rows => Prod.mk rows <$> probe rows) initial := by
  intro P
  let c := fun k => PrefixHashRead.shaAt k reads
  let cover := ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)
  have covers : IsQueryBoundP P cover 0 := by
    apply isQueryBoundP_bind (n := 0) (m := 0)
    · rw [liftComp_eq_liftM]
      apply IsQueryBoundP.of_imp _ (isQueryBoundP_liftM_isRight _)
      rintro (_ | _) h
      · exact False.elim h
      · rfl
    · intro words _
      rw [isQueryBoundP_map_iff]
      exact registeredRows_addressRange base I v parsed req source keys p pk nonce client words shake logs
  have within : IsQueryBoundP (P >>= fun rows => Prod.mk rows <$> probe rows) cover 0 :=
    isQueryBoundP_bind (m := 0) covers (fun rows _ => (isQueryBoundP_map_iff ..).2 (inside rows))
  obtain ⟨ks,law⟩ := physicalClient_mixture fitI initial c _ within agree fresh
  refine ⟨ks,EvalDistEq.trans ?_ law⟩
  unfold annotatedRows
  simp only [map_bind,bind_pure_comp,Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro x
  simp only [P,registeredRawRows,simulateQ_bind,simulateQ_map,Signing.simulateQ_fixed_liftCoins,fixed,partnerSHA_original,
    map_pure,bind_pure_comp,bind_assoc,MultiUser.DigestSigning.fixedRun,Functor.map_map]
  exact EvalDistEq.rfl

/-- The selected BBS and device collision flag is measured on the very
public table and selected rows used by the accountability proof. -/
theorem annotatedRows_selectedComparisons (initial : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads)
    (fitI : limbs*base.transfer.reps ≤ 65536) (which : List Row → List SelectedComparison) :
    let P := registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs
    ∃ ks : Finset ByteArray, ((fun z => (z.2,
      fieldB0Hit z.1 ((which z.2).map (fun c => c.inputs z.1)))) <$>
      annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (P >>= fun rows => Prod.mk rows <$> checkSelectedComparisons (which rows)) initial := by
  exact annotatedRows_withReport base I v parsed req source p pk nonce reads keys client shake logs initial
    fresh agree fitI (fun rows => checkSelectedComparisons (which rows))
    (fun H rows => fieldB0Hit H ((which rows).map (fun c => c.inputs H)))
    (fun rows => checkSelectedComparisons_range (which rows)) (fun H rows => checkSelectedComparisons_fixed H (which rows))

end DeviceBinding.AnonymousEnrollment.Search
