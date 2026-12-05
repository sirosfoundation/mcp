-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosureOctetsReplay
import DeviceBinding.MixedPublicShakeExecution

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd Rewinding
open CanonicalFourSlot Socket
open Signing.ReplayAuxiliary (relay relay_aux)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def injectPublic {B E A : Type} {Base : OracleSpec B} {Aux : OracleSpec E}
    (P : OracleComp Aux A) : OracleComp (Base + Aux) A :=
  simulateQ (fun t => ((Base + Aux).query (.inr t) : OracleComp (Base + Aux) _)) P

private theorem relay_public {B N E A S : Type} {Base : OracleSpec B} {Next : OracleSpec N} {Aux : OracleSpec E}
    (handler : QueryImpl Base (StateT S (OracleComp Next))) (P : OracleComp Aux A) (st : S) :
    (simulateQ (relay handler) (injectPublic (Base := Base) P)).run st =
      (fun a => (a, st)) <$> injectPublic (Base := Next) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [injectPublic, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    rw [relay_aux handler t st, bind_map_left]
    exact bind_congr ih

private theorem relay_publication_map {B N E A C D R S : Type}
    {Base : OracleSpec B} {Next : OracleSpec N} {Aux : OracleSpec E}
    (handler : QueryImpl Base (StateT S (OracleComp Next))) (P : OracleComp (Base + Aux) A)
    (post : A → OracleComp Aux C) (combine : A → C → D) (project : D × S → R) (st : S) :
    project <$> (simulateQ (relay handler) (do
      let a ← P
      let b ← injectPublic (post a)
      pure (combine a b))).run st = (do
      let z ← (simulateQ (relay handler) P).run st
      let b ← injectPublic (post z.1)
      pure (project (combine z.1 b,z.2))) := by
  simp only [simulateQ_bind, StateT.run_bind, relay_public, bind_map_left, simulateQ_pure,
    StateT.run_pure, map_bind, map_pure]

private theorem tapePass_publication {A B : Type} (P : OracleComp Client A)
    (post : A → OracleComp ReplayAux B) (memo : ReplayMemo) :
    tapePass (P >>= fun a => injectPublic (post a)) memo =
      (do let z ← tapePass P memo
          let b ← injectPublic (post z.1.1)
          pure ((b,z.1.2),z.2)) := by
  let addressed := (fun z : A × Signing.PassLog P256Scalar ByteArray => (z.1,z.2.2)) <$>
    (simulateQ (relay addressPhysical) P).run (0, [])
  let taped := (fun z : (A × SigningLog) × (fixedTape.World × fixedTape.Cursor) => (z.1,z.2.1)) <$>
    (simulateQ (relay Signing.fixedTapePassImpl) addressed).run (memo.1, fixedTape.begin)
  have first : (fun z : B × Signing.PassLog P256Scalar ByteArray => (z.1,z.2.2)) <$>
      (simulateQ (relay addressPhysical) (P >>= fun a => injectPublic (post a))).run (0, []) =
      (do let z ← addressed
          let b ← injectPublic (post z.1)
          pure (b,z.2)) := by
    simpa only [addressed, bind_pure, bind_map_left] using
      relay_publication_map addressPhysical P post (fun _ b => b) (fun z => (z.1,z.2.2)) (0, [])
  have second : (fun z : (B × SigningLog) × (fixedTape.World × fixedTape.Cursor) => (z.1,z.2.1)) <$>
      (simulateQ (relay Signing.fixedTapePassImpl) (do
        let z ← addressed
        let b ← injectPublic (post z.1)
        pure (b,z.2))).run (memo.1,fixedTape.begin) =
      (do let z ← taped
          let b ← injectPublic (post z.1.1)
          pure ((b,z.1.2),z.2)) := by
    simpa only [taped, bind_map_left] using relay_publication_map Signing.fixedTapePassImpl addressed
      (fun z => post z.1) (fun z b => (b,z.2)) (fun z => (z.1,z.2.1)) (memo.1,fixedTape.begin)
  unfold tapePass Signing.ReplayAuxiliary.forwardTapePass
  rw [first, second]
  simpa only [taped, addressed, bind_map_left] using relay_publication_map Signing.Table.forward taped
    (fun z => post z.1.1) (fun z b => ((b,z.1.2),z.2)) (fun z => (z.1.1,z.1.2,z.2)) memo.2

private theorem simulateQ_publication_rows {I A B : Type} {spec : OracleSpec I} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (read : A → OracleComp spec B) (xs : List A) :
    simulateQ impl (xs.mapM read) = xs.mapM fun x => simulateQ impl (read x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, ih]

private def disclosurePublicationAux (rows : List (List ByteArray)) : OracleComp ReplayAux (List (List Nat)) :=
  rows.mapM (List.mapM fun w => ReplayAux.query (.inl (.inr (disclosureOctetsTag,w))))

private theorem injectDisclosurePublication (rows : List (List ByteArray)) :
    injectPublic (Base := Physical) (disclosurePublicationAux rows) = readDisclosureOctets rows := by
  simp only [injectPublic, disclosurePublicationAux, readDisclosureOctets, simulateQ_publication_rows,
    simulateQ_spec_query, scalar]

/-- The reduction's wallet attaches the actual public disclosure scalars
with the supplied packaging function. -/
def publishedDisclosureWallet {RawOut Out : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (wallet : OracleComp Client RawOut) : OracleComp Client Out := do
  let (out,values) ← decorateDisclosures plan wallet
  pure (wire out values)

/-- The reduction charges three SHA reads per mapped OCTETS disclosure.
The publication performs no signing or SHAKE queries. -/
theorem publishedDisclosureWallet_budget {RawOut Out : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (wallet : OracleComp Client RawOut) (qH qG s D : Nat)
    (sha : PFunctor.FreeM.IsChargeBound wallet clientShaCharge qH)
    (shake : IsQueryBoundP wallet asksShake qG)
    (sign : IsQueryBoundP wallet (fun t => physicalSignCost t = true) s)
    (entries : ∀ o, disclosureCount (plan o) ≤ D) :
    PFunctor.FreeM.IsChargeBound (publishedDisclosureWallet plan wire wallet) clientShaCharge (qH + 3*D) ∧
    IsQueryBoundP (publishedDisclosureWallet plan wire wallet) asksShake qG ∧
    IsQueryBoundP (publishedDisclosureWallet plan wire wallet) (fun t => physicalSignCost t = true) s := by
  unfold publishedDisclosureWallet
  refine ⟨(decorateDisclosures_sha plan wallet qH D sha entries).bind (B₂ := 0) fun _ =>
    PFunctor.FreeM.isChargeBound_pure _, ?_, ?_⟩
  · exact isQueryBoundP_bind (n := qG) (m := 0) (decorateDisclosures_shake plan wallet qG shake)
      fun _ _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind (n := s) (m := 0) (decorateDisclosures_sign plan wallet s sign)
      fun _ _ => isQueryBoundP_pure _ _ _

private theorem originalClient_published {RawOut Out : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (wallet : OracleComp Client RawOut) :
    originalClient (publishedDisclosureWallet plan wire wallet) = (do
      let z ← originalClient wallet
      let values ← readDisclosureOctets (plan z.1)
      pure (wire z.1 values,z.2)) := by
  have prepare : publishedDisclosureWallet plan wire wallet =
      (wallet >>= fun o => injectPublic ((wire o) <$> disclosurePublicationAux (plan o))) := by
    change publishedDisclosureWallet plan wire wallet =
      (wallet >>= fun o => simulateQ (fun t => (Client.query (.inr t) : OracleComp Client _))
        ((wire o) <$> disclosurePublicationAux (plan o)))
    simp only [publishedDisclosureWallet, decorateDisclosures, bind_assoc, pure_bind, simulateQ_map]
    apply bind_congr
    intro o
    rw [← injectDisclosurePublication (plan o), map_eq_bind_pure_comp]
    rfl
  rw [prepare]
  unfold originalClient
  rw [tapePass_publication]
  simp only [injectPublic, simulateQ_map, map_bind, map_pure, bind_map_left]
  simp only [← injectDisclosurePublication]
  rfl

/-- The original public-byte publication can occur after the logical tape
pass. The exact raw program retains both the logical and physical signing
logs and performs the publication reads on the same continuing cache. -/
theorem publishedDisclosureWallet_original_prefix {RawOut Out : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (wallet : OracleComp Client RawOut)
    (secret : P256Scalar) (sh : ByteArray → Prefix128) (log : SigningLog) :
    lowerRaw (compileMarked secret sh (originalClient (publishedDisclosureWallet plan wire wallet)) log) = (do
      let z ← lowerRaw (compileMarked secret sh (originalClient wallet) log)
      let vals ← readDisclosureOctetsRaw (plan z.1.1)
      pure ((wire z.1.1 vals,z.1.2),z.2)) := by
  rw [originalClient_published]
  simp only [compileMarked_bind, lowerRaw_bind, readDisclosureOctets_lowerRaw, bind_map_left]
  rfl

private def verifierDisclosureWord (word : ByteArray) : OracleComp VerifierReads Nat := do
  let b0 ← VerifierReads.query (.inl (b0Key word disclosureOctetsTag))
  let b1 ← VerifierReads.query (.inl (blockKey b0.val 1 disclosureOctetsTag))
  let b2 ← VerifierReads.query (.inl (blockKey (b0.val ^^^ b1.val) 2 disclosureOctetsTag))
  pure (bbsScalarView (toFieldWord (output b1 b2)))

/-- The actual verifier recomputes disclosed OCTETS values using its own
read-only public SHA port before invoking the retained byte reader. -/
def readAfterDisclosurePublication {RawOut Out A : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (read : Out → OracleComp VerifierReads A)
    (out : RawOut) : OracleComp VerifierReads A := do
  let vals ← (plan out).mapM (List.mapM verifierDisclosureWord)
  read (wire out vals)

private theorem readAfterPublication_raw {RawOut Out A : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (read : Out → OracleComp VerifierReads A)
    (out : RawOut) (sh : ByteArray → Prefix128) :
    runVerifierReads sh (readAfterDisclosurePublication plan wire read out) = (do
      let vals ← readDisclosureOctetsRaw (plan out)
      runVerifierReads sh (read (wire out vals))) := by
  have one (word : ByteArray) : runVerifierReads sh (verifierDisclosureWord word) =
      bbsScalarView <$> nativeExpand word disclosureOctetsTag := by
    simp only [runVerifierReads, verifierDisclosureWord, nativeExpand, expand, simulateQ_bind,
      simulateQ_spec_query, simulateQ_pure, map_bind, map_pure]
    rfl
  have rows : runVerifierReads sh ((plan out).mapM (List.mapM verifierDisclosureWord)) =
      readDisclosureOctetsRaw (plan out) := by
    simpa only [runVerifierReads, readDisclosureOctetsRaw, simulateQ_publication_rows] using
      congrArg (fun f => (plan out).mapM (List.mapM f)) (funext one)
  have bindReads {B C : Type} (P : OracleComp VerifierReads B) (next : B → OracleComp VerifierReads C) :
      runVerifierReads sh (P >>= next) = (runVerifierReads sh P >>= fun b => runVerifierReads sh (next b)) := by
    simp only [runVerifierReads, simulateQ_bind]
  rw [readAfterDisclosurePublication, bindReads, rows]

/-- Moving the public publication across the wallet boundary preserves the
entire original byte program, including the adaptive reads after publication. -/
theorem originalReadVerifier_publication {RawOut Out : Type} (plan : RawOut → List (List ByteArray))
    (wire : RawOut → List (List Nat) → Out) (wallet : OracleComp Client RawOut)
    (secret : P256Scalar) (sh : ByteArray → Prefix128) (log : SigningLog)
    (read : Out → OracleComp VerifierReads (Option ByteArray)) :
    originalReadVerifier secret sh wallet log (readAfterDisclosurePublication plan wire read) =
      originalReadVerifier secret sh (publishedDisclosureWallet plan wire wallet) log read := by
  simp only [originalReadVerifier, publishedDisclosureWallet_original_prefix, readAfterPublication_raw, bind_assoc, pure_bind]

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 RawOut Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable [SampleableType Nonce]

/-- The same program equality with the genuine domain setup, issuer,
pre-nonce issuance, and sampled enrolled device. -/
theorem randomProvisionedRead_publication (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (plan : RawOut → List (List ByteArray)) (wire : RawOut → List (List Nat) → Out)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (sh : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client RawOut) :
    randomProvisionedRead payload issuers (fun a pk n => readAfterDisclosurePublication plan wire (read a pk n))
      width sh signedIndex pre wallet =
      randomProvisionedRead payload issuers read width sh signedIndex pre
        (fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q)) := by
  simp only [randomProvisionedRead, provisionIssuer, enrolledReadVerifier, originalReadVerifier_publication]

/-- On the two lazy public tables the original raw wallet and verifier-side
publication have exactly the acceptance and freshness law of the adapted
reduction wallet. The published rows and the later verifier reads use the
same cache in both cases. -/
theorem mixedRandomProvisionedRead_publication_law (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (plan : RawOut → List (List ByteArray)) (wire : RawOut → List (List Nat) → Out)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client RawOut) (cache : Cache) :
    runMixedPublic (mixedRandomProvisionedRead payload issuers
      (fun a pk n => readAfterDisclosurePublication plan wire (read a pk n)) width signedIndex pre wallet) cache =ᵈ
    runMixedPublic (mixedRandomProvisionedRead payload issuers read width signedIndex pre
      (fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q))) cache := by
  let source := fun a pk n => readAfterDisclosurePublication plan wire (read a pk n)
  let reduction := fun st n Q => publishedDisclosureWallet plan wire (wallet st n Q)
  obtain ⟨ftActual,actual⟩ := randomProvisionedRead_lazyPublic_law payload issuers source width signedIndex pre wallet cache
  obtain ⟨ftReduction,augmented⟩ := randomProvisionedRead_lazyPublic_law payload issuers read width signedIndex
    pre reduction cache
  let keys := ftActual ∪ ftReduction
  have left := actual keys Finset.subset_union_left
  have right := augmented keys Finset.subset_union_right
  have same : (liftComp ($ᵗ (↥keys → Prefix128)) Raw >>= fun table =>
      randomProvisionedRead payload issuers source width (exteriorShakeTable keys table) signedIndex pre wallet) =
      (liftComp ($ᵗ (↥keys → Prefix128)) Raw >>= fun table =>
      randomProvisionedRead payload issuers read width (exteriorShakeTable keys table) signedIndex pre reduction) := by
    apply bind_congr
    intro table
    exact randomProvisionedRead_publication payload issuers plan wire read width (exteriorShakeTable keys table)
      signedIndex pre wallet
  refine left.symm.trans ?_
  rw [same]
  exact right

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
