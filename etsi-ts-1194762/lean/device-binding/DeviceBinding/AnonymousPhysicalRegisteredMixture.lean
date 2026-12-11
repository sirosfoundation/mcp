-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalClientMixture

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {honest limbs N L S T U V : Nat}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The actual public SHA program draws its own proposed SHAKE words. Its
return includes rejected rows and rows with an empty list of useful siblings. -/
noncomputable def registeredRawRows (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) :
    OracleComp Raw (List (LayoutRow base × WalletLog honest)) := do
  let words ← liftComp ($ᵗ (Fin S → Prefix128)) Raw
  (fun z => z.1.1.1) <$> run keys (compiled
    (registeredRows base I v parsed req source p pk nonce wallet S T U V words shake)
    (fun _ => none)) logs

/-- No additional public-hash assumption: the ordinary lazy SHA table gives
exactly the same row distribution as first fixing the exterior and then
drawing the analytical search partners, SHAKE words and real signing runs. -/
theorem registeredRawRows_mixture (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (shake : LocalShakeCache) (logs : Logs honest) (initial c : SharedShaXmd.Cache)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none)
    (agree : ∀ k, initial (replayAddress 0 k) = c k) (fit : limbs*base.transfer.reps ≤ 65536) :
    ∃ supportKeys : Finset ByteArray,
      (do let ext ← $ᵗ (↥supportKeys → BindingDigest)
          let x ← Search.samplePartnerCoins limbs base.transfer.reps T U V
          let words ← $ᵗ (Fin S → Prefix128)
          let H := partnerSHA c (fun k => if h : k ∈ supportKeys then ext ⟨k,h⟩ else 0) x
          Prod.fst <$> (Prod.fst <$> (Prod.fst <$> fixedRun H keys (compiled
            (registeredRows base I v parsed req source p pk nonce wallet S T U V words shake)
            (fun _ => none)) logs))) =ᵈ
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredRawRows base I v parsed req source keys p pk nonce wallet S T U V shake logs) initial := by
  let P := registeredRawRows base I v parsed req source keys p pk nonce wallet S T U V shake logs
  let e := basePoolEmbedding base.transfer.reps T U V
  have covered : IsQueryBoundP P (ReplayTable.outsideImage e) 0 := by
    apply isQueryBoundP_bind (n := 0) (m := 0)
    · rw [liftComp_eq_liftM]
      apply IsQueryBoundP.of_imp _ (isQueryBoundP_liftM_isRight _)
      rintro (n | m) bad
      · exact False.elim bad
      · rfl
    · intro words _
      rw [isQueryBoundP_map_iff]
      exact registeredRows_addressRange base I v parsed req source keys p pk nonce wallet words shake logs
  obtain ⟨ks,law⟩ := physicalClient_mixture fit initial c P covered agree fresh
  refine ⟨ks, EvalDistEq.trans ?_ law⟩
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro x
  simp only [P,registeredRawRows,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,simulateQ_map,fixedRun,Functor.map_map]
  exact EvalDistEq.rfl

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
