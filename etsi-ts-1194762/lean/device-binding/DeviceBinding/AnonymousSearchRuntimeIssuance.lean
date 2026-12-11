-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRuntimeOriginal
import DeviceBinding.AnonymousSearchPickedIssuance

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
local notation "Out" => SelectedOutput base
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "VR" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "PT" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation Out limbs base.transfer.reps
variable (req : Profile → (ConfiguredBbsPublicKey (base.issuerSetup bp2)) → ByteArray → AnnexPresentationRequest)
variable (source : Profile → (ConfiguredBbsPublicKey (base.issuerSetup bp2)) → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable {schema : Schema L base.transfer.bx limbs}
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials Rewinding
variable {State : Type} {S T U V : Nat}
variable (p : Profile) (pre : PublicPrefix schema (ConfiguredBbsPublicKey (base.issuerSetup bp2)) BlsG1 State honest controlled)
variable (nonce : ByteArray) (shake : ByteArray → Prefix128) (reads : List PrefixHashRead)
variable (outside : ByteArray → BindingDigest)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Row" => LayoutRow base × WalletLog honest

/-- On the supported registered common family, apply the actual native
issuer extractor to the selected rows, keeping the oldest original, its
issue records, verifier bytes, and per-device signing log. -/
theorem supportedPickedIssuance
    (sampled : (req p pre.issuerKey nonce).nonce = nonce) (domain : pre.domain = issuer.domain)
    (indexes : base.layout.layout.limbsSignedIndex = schema.deviceIndex)
    (k : K) (honestIssuer : issuer = (I).pk k) (prefixIssuer : pre.issuerKey = issuer)
    (indexFits : limbs * base.transfer.reps ≤ 65536) (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (valid : base.transfer.Valid) (g h : TomPoint) :
    let fit := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let admit := nativeSearchCheck base I VR p check g h valid
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I VR PT req source p pre.issuerKey nonce client
    family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (tables y) tab (simulateQ (nativeAt shake) ((phase words y.2).wallet P)))) →
    ∀ (x : PartnerCoins limbs base.transfer.reps T U V) (c : Center) (a : Obs),
      let report := fun j => family (x,j)
      let table := fillSHA cache (originalPartnerTable cache outside x)
      let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []
      rowCenter base (report (.inl ())) = some c → (report (.inl ())).1.parsed = some a → admit a = true →
      (∀ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) = none) →
      (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
        cache (firstAddress table (roleInput k c.binding) (roleDST k)) = none) →
      cache (blockKey c.bbsSeed.val 1 bbsTag) = none →
      (∀ z, pickRegistered base p fit admit S T U V rows = some z → z.shake ≠ none → ¬z.auxMiss →
        z.original = report (.inl ()) ∧ rows.getLast? = some z.original ∧
        let orig := oldestOriginal base I schema p pre nonce z.original
        registeredEvidence base I schema p pre nonce reads rows = some ⟨orig,reads,rows⟩ ∧
        ∃ accepted, MatchedOriginal base.pedersen VR orig accepted a ∧ orig.issuerKey = (I).pk k ∧
          PickedIssuance base I VR PT p orig accepted k z a (fillSHA cache outside) table g h valid) ∨
      scheduledFieldCollision base p table c a report := by
  intro fit admit cache tables P hf
  have main := supportedPickedMatched base I VR PT req source p pre.issuerKey nonce shake reads indexFits outside check
    words tab client family (message base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok) valid g h hf
  have wires := familyWires base I VR PT req source p pre.issuerKey nonce shake reads outside words tab client family hf
  intro x c a report table rows center actual pass freshT freshF freshB
  rcases main x c a center actual pass freshT freshF freshB with matched | collision
  · left
    intro z selected present complete
    obtain ⟨old,last,checks⟩ := matched z selected present complete
    refine ⟨old,last,pickedOriginal_evidence base I p nonce reads schema pre rows z last,?_⟩
    let orig := oldestOriginal base I schema p pre nonce z.original
    have wire := wires x (.inl ())
    dsimp only at wire
    have originalTable : phaseTable cache outside words (x,.inl ()) = table := partnerSHA_original cache outside x
    rw [originalTable] at wire
    have snapshot : orig.accepted = retainedReadAt (registeredMode1Reader base req source) table shake
        p pre.issuerKey nonce orig.presentation := by
      change z.original.1.original.accepted = retainedReadAt _ _ _ _ _ _ z.original.1.original.wire
      rw [old]
      exact wire.1
    have read : evalVerifierReads table shake (parsedReadback base req source I VR PT p pre.issuerKey nonce orig.presentation) = some a := by
      change evalVerifierReads table shake (parsedReadback base req source I VR PT p pre.issuerKey nonce z.original.1.original.wire) = _
      rw [old]
      exact wire.2.1.symm.trans actual
    obtain ⟨accepted,src,pk,_,_⟩ := matchedOriginal base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
      req source orig table shake a sampled domain indexes snapshot read
    exact ⟨accepted,src,prefixIssuer.trans honestIssuer,
      pickedIssuance_of_checks base I VR PT p orig accepted k z a (fillSHA cache outside) table g h valid src
        (pk.trans honestIssuer) checks⟩
  · exact Or.inr collision

end DeviceBinding.AnonymousEnrollment.Search.Runtime
