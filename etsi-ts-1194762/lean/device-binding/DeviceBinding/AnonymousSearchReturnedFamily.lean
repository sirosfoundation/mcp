-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalSearchLoss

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


/-- Every result of the actual registered signer client has an eager family
witness on the same partner coins and replacement words. This lifts
supported-family issuance proofs to the rows emitted by that client. -/
theorem registeredRows_supportedFamily (keys : Fin honest → EnrollmentSecret) (pk : I.PK)
    (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray) (initial : LocalShakeCache)
    (logs : Logs honest) (reads : List PrefixHashRead) (outside : ByteArray → BindingDigest)
    (words : Fin S → Prefix128) (x : PartnerCoins limbs base.transfer.reps T U V) (rows : List Row) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    rows ∈ support ((fun z => z.1.1.1) <$> MultiUser.DigestSigning.fixedRun (partnerSHA cache outside x) keys (compiled
      (registeredRows base I v parsed req source p pk nonce client S T U V words initial) (fun _ => none)) logs) →
    ∃ (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
      (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row),
      family ∈ support (fixedTape.eagerTable (fun y =>
        signedPass (tables y) tab (simulateQ (nativeAt shake) ((phase words y.2).wallet P)))) ∧
      rows = evalCollect (fun j => family (x,j)) (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 [] := by
  intro cache tables P hit
  obtain ⟨addresses,shakeKeys,law⟩ := registeredRows_eagerFamily_common base I v parsed req source
    (partnerSHA cache outside (n := limbs) (reps := base.transfer.reps) (T := T) (U := U) (V := V))
    keys p pk nonce client S T U V words initial (fun _ => logs)
  rw [← support_eq_of_evalDistEq (law x),support_map] at hit
  obtain ⟨F,mem,rfl⟩ := hit
  simp only [mem_support_bind_iff] at mem
  obtain ⟨sig,_,sh,_,hf⟩ := mem
  exact ⟨(fun k => (sh k).getD 0),(fun k => (sig k).getD none),F,hf,rfl⟩

/-- The extra ordinary SHA table retained for collision accounting is
precisely the table of the same original that yielded the physical rows. -/
theorem annotatedRows_supportedFamily (keys : Fin honest → EnrollmentSecret) (pk : I.PK)
    (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray) (initial : LocalShakeCache)
    (logs : Logs honest) (reads : List PrefixHashRead) (ks : Finset ByteArray)
    (H : ByteArray → BindingDigest) (rows : List Row)
    (mem : (H,rows) ∈ support (annotatedRows base I v parsed req source p pk nonce reads ks keys client
      initial logs S T U V)) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let P := registeredRow base I v parsed req source p pk nonce client
    ∃ (outside : ByteArray → BindingDigest) (x : PartnerCoins limbs base.transfer.reps T U V)
      (words : Fin S → Prefix128) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
      (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row),
      H = fillSHA cache (originalPartnerTable cache outside x) ∧
      family ∈ support (fixedTape.eagerTable (fun y =>
        signedPass (phaseTable cache outside words y) tab (simulateQ (nativeAt shake) ((phase words y.2).wallet P)))) ∧
      rows = evalCollect (fun j => family (x,j)) (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 [] := by
  intro cache P
  unfold annotatedRows at mem
  rw [mem_support_bind_iff] at mem
  obtain ⟨ext,_,h⟩ := mem
  rw [mem_support_bind_iff] at h
  obtain ⟨z,hz,hret⟩ := h
  simp only [support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hret
  rcases hret with ⟨rfl,rfl⟩
  simp only [mem_support_bind_iff] at hz
  obtain ⟨x,_,words,_,both⟩ := hz
  rw [support_map] at both
  obtain ⟨rows',hrows,rfl⟩ := both
  let outside := fun k => if h : k ∈ ks then ext ⟨k,h⟩ else 0
  obtain ⟨shake,tab,F,hF,originalRows⟩ := registeredRows_supportedFamily base I v parsed req source p keys pk nonce
    client initial logs reads outside words x rows' hrows
  exact ⟨outside,x,words,shake,tab,F,rfl,hF,originalRows⟩

end DeviceBinding.AnonymousEnrollment.Search
