-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerEvidenceSuffix
import DeviceBinding.AnonymousRegisteredIssuerRecorded

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open Signing.ReplayAuxiliary (embed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem evalMixed_liftCoins {A : Type} (P : ProbComp A)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (liftComp P MixedPublicReads) sha shake =
      (fun a => ((a,sha),shake)) <$> P := by
  have liftRaw : Signing.ReplayAuxiliary.embed (Aux := ShakePort) (liftComp P Raw) =
      liftComp P MixedPublicReads := by
    induction P using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q cont ih =>
      simp only [liftComp_bind]
      change Signing.ReplayAuxiliary.embed (Aux := ShakePort)
        ((Raw.query (.inl q) : OracleComp Raw _) >>= _) =
          (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
      simp only [Signing.ReplayAuxiliary.embed, simulateQ_bind, simulateQ_spec_query] at ih ⊢
      exact bind_congr fun a => ih a
  rw [← liftRaw, evalMixed_raw, rawRun_coins, Functor.map_map]

/-- An independent key draw commutes with an adaptive public prefix under the
actual lazy SHA and SHAKE handlers, retaining both final caches. -/
theorem evalMixed_independent_key_swap {A B K : Type}
    (P : OracleComp MixedPublicReads A) (coins : ProbComp K)
    (next : A → K → OracleComp MixedPublicReads B)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (do let a ← P; let k ← liftComp coins MixedPublicReads; next a k) sha shake =ᵈ
      evalMixed (do let k ← liftComp coins MixedPublicReads; let a ← P; next a k) sha shake := by
  simp only [evalMixed_bind, evalMixed_liftCoins, bind_map_left]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _


variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead

/-- The nonce-bearing keyed setup split at its actual registration decision. -/
theorem registeredSetupKeyedRecorded_split (pub : Fin honest → PublicKey) :
    registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub =
      (do let (controlledKeys,reads) ← recordPrefix (choose pub)
          match register pub controlledKeys with
          | none => pure (none,reads)
          | some registry => do
            let k ← liftComp I.keyGen MixedPublicReads
            let ((state,issued),later) ← recordPrefixFrom
              ((simulateQ (issueStep I k registry schema)
                (pre (I.pk k) registry.publicKey)).run []) reads
            let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
            pure (some ((k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),nonce),later)) := by
  unfold registeredSetupKeyedRecorded
  rw [RegisteredIssuer.publicPrefixKeyed_recorded_split]
  simp only [bind_assoc]
  apply bind_congr
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h]
  | some registry =>
    simp only [h, bind_assoc]
    apply bind_congr
    intro k
    apply bind_congr
    rintro ⟨⟨state,issued⟩,later⟩
    rfl

/-- Key generation is unconditional after the public registration read; the
key is erased if registration fails. -/
noncomputable def registeredSetupKeyedDelayed (pub : Fin honest → PublicKey) :
    OracleComp MixedPublicReads KCaptured := do
  let (controlledKeys,reads) ← recordPrefix (choose pub)
  let k ← liftComp I.keyGen MixedPublicReads
  match register pub controlledKeys with
  | none => pure (none,reads)
  | some registry => do
    let ((state,issued),later) ← recordPrefixFrom
      ((simulateQ (issueStep I k registry schema)
        (pre (I.pk k) registry.publicKey)).run []) reads
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    pure (some ((k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),nonce),later)

/-- The challenger samples the issuer key before any public registration read. -/
noncomputable def registeredSetupKeyedEarly (pub : Fin honest → PublicKey) :
    OracleComp MixedPublicReads KCaptured := do
  let k ← liftComp I.keyGen MixedPublicReads
  let (controlledKeys,reads) ← recordPrefix (choose pub)
  match register pub controlledKeys with
  | none => pure (none,reads)
  | some registry => do
    let ((state,issued),later) ← recordPrefixFrom
      ((simulateQ (issueStep I k registry schema)
        (pre (I.pk k) registry.publicKey)).run []) reads
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    pure (some ((k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),nonce),later)

/-- The actual lazy SHA/SHAKE handler can draw the unused issuer key on the
registration-abort branch without changing either cache or output. -/
theorem registeredSetupKeyed_live_delayed (pub : Fin honest → PublicKey)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) sha shake =ᵈ
      evalMixed (registeredSetupKeyedDelayed base I schema choose pre (Nonce := Nonce) pub) sha shake := by
  rw [registeredSetupKeyedRecorded_split]
  unfold registeredSetupKeyedDelayed
  simp only [evalMixed_bind]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨⟨⟨controlledKeys,reads⟩,afterSHA⟩,afterShake⟩ _
  cases h : register pub controlledKeys with
  | none =>
    simp only [h, evalMixed_liftCoins, evalMixed_bind, bind_map_left]
    simpa only [evalMixed, simulateQ_pure, StateT.run_pure] using
      (OracleComp.EvalDistEq.bind_const I.keyGen
        (pure (((none,reads),afterSHA),afterShake) : ProbComp _)).symm
  | some registry =>
    simp only [h, evalMixed_bind, evalMixed_liftCoins, bind_map_left]
    exact EvalDistEq.rfl

/-- Exact key-sampling reorder for the actual recorded prefix, jointly
retaining its SHA and SHAKE caches, read log and nonce-bearing context. -/
theorem registeredSetupKeyed_live_reorder (pub : Fin honest → PublicKey)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) sha shake =ᵈ
      evalMixed (registeredSetupKeyedEarly base I schema choose pre (Nonce := Nonce) pub) sha shake := by
  apply (registeredSetupKeyed_live_delayed base I schema choose pre pub sha shake).trans
  let tail : ((Fin controlled → PublicKey) × List PrefixHashRead) → I.K →
      OracleComp MixedPublicReads KCaptured := fun z k =>
    match register pub z.1 with
    | none => pure (none,z.2)
    | some registry => do
      let ((state,issued),later) ← recordPrefixFrom
        ((simulateQ (issueStep I k registry schema)
          (pre (I.pk k) registry.publicKey)).run []) z.2
      let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
      pure (some ((k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),nonce),later)
  change evalMixed (recordPrefix (choose pub) >>= fun z =>
      liftComp I.keyGen MixedPublicReads >>= fun k => tail z k) sha shake =ᵈ
    evalMixed (liftComp I.keyGen MixedPublicReads >>= fun k =>
      recordPrefix (choose pub) >>= fun z => tail z k) sha shake
  exact evalMixed_independent_key_swap (recordPrefix (choose pub)) I.keyGen tail sha shake

end DeviceBinding.AnonymousEnrollment.Search
