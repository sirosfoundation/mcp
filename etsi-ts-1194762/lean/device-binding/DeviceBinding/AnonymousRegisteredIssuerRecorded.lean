-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerKeySwap
import DeviceBinding.AnonymousPrefixBudgetReadback

namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {honest controlled L width limbs : Nat} {G1 State : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

/-- The public issuer prefix before fixing SHA/SHAKE tables. Issuance is sent
through the BBS signing port; all public reads remain visible for recording. -/
noncomputable def publicPrefixForwardRaw (pub : Fin honest → PublicKey) (pk : I.PK) :
    OracleComp (IssuerPorts G1 L)
      (Option (PublicPrefix schema I.PK G1 State honest controlled)) := do
  let controlledKeys ← simulateQ
    (fun q => ((IssuerPorts G1 L).query (.inl q) :
      OracleComp (IssuerPorts G1 L) (MixedPublicReads.Range q))) (choose pub)
  match register pub controlledKeys with
  | none => pure none
  | some registry =>
    let (state,issued) ← (simulateQ (issueForward I registry schema pk)
      (pre pk registry.publicKey)).run []
    pure (some ⟨registry,pk,I.dom pk,state,issued⟩)

omit [AddCommGroup G1] [Module BLSScalar G1] in
private theorem issueChallenger_liftComp {A : Type} (k : I.K)
    (P : OracleComp MixedPublicReads A) (record : List (Fin L → BLSScalar)) :
    (simulateQ (issueChallenger I k)
      (simulateQ (fun q => ((IssuerPorts G1 L).query (.inl q) :
      OracleComp (IssuerPorts G1 L) (MixedPublicReads.Range q))) P)).run record =
      (fun a => (a,record)) <$> P := by
  induction P using OracleComp.inductionOn generalizing record with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      issueChallenger, StateT.run_lift, map_bind, bind_map_left, pure_bind]
    simp only [bind_assoc, bind_map_left, pure_bind, map_bind]
    exact bind_congr fun r => ih r record

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- This raw challenger coupling retains the full public-read program and the
complete successful signing vector list. In particular it remains valid
inside `recordPrefix`, so the nonce suffix receives its actual read log. -/
theorem publicPrefixForwardRaw_joint (pub : Fin honest → PublicKey) (k : I.K) :
    (simulateQ (issueChallenger I k)
      (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run [] =
      (do let controlledKeys ← choose pub
          match register pub controlledKeys with
          | none => pure (none,[])
          | some registry => do
            let (state,issued) ← (simulateQ (issueStep I k registry schema)
              (pre (I.pk k) registry.publicKey)).run []
            pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
              successfulVectors registry schema issued)) := by
  unfold publicPrefixForwardRaw
  simp only [simulateQ_bind, StateT.run_bind, issueChallenger_liftComp, map_bind,
    StateT.run_pure, simulateQ_pure, pure_bind]
  simp only [bind_map_left]
  apply bind_congr
  intro controlledKeys
  cases h : register pub controlledKeys with
  | none => simp [h]
  | some registry =>
    simp only [h, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      map_bind, bind_map_left, pure_bind]
    have joint := issueForward_joint I registry schema k
      (pre (I.pk k) registry.publicKey) []
    simp only [successfulVectors, List.map_nil] at joint
    rw [joint]
    simp [successfulVectors, bind_map_left, map_bind, pure_bind]

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Recording every public prefix read preserves the raw challenger identity. -/
theorem publicPrefixForwardRaw_recorded (pub : Fin honest → PublicKey) (k : I.K) :
    recordPrefix ((simulateQ (issueChallenger I k)
      (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run []) =
    recordPrefix (do
      let controlledKeys ← choose pub
      match register pub controlledKeys with
      | none => pure (none,[])
      | some registry => do
        let (state,issued) ← (simulateQ (issueStep I k registry schema)
          (pre (I.pk k) registry.publicKey)).run []
        pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
          successfulVectors registry schema issued)) := by
  rw [publicPrefixForwardRaw_joint]


omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The actual keyed prefix records registration reads before drawing the
issuer key; later issuance reads are then appended to that same log. -/
theorem publicPrefixKeyed_recorded_split (pub : Fin honest → PublicKey) :
    recordPrefix (publicPrefixKeyed I schema choose pre pub) =
      (do let (controlledKeys,reads) ← recordPrefix (choose pub)
          match register pub controlledKeys with
          | none => pure (none,reads)
          | some registry => do
            let k ← liftComp I.keyGen MixedPublicReads
            let ((state,issued),later) ← recordPrefixFrom
              ((simulateQ (issueStep I k registry schema)
                (pre (I.pk k) registry.publicKey)).run []) reads
            pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),later)) := by
  unfold publicPrefixKeyed recordPrefix
  rw [recordPrefixFrom_bind]
  apply bind_congr
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h, recordPrefixFrom]
  | some registry =>
    simp only [h, recordPrefixFrom_bind, recordPrefixFrom_coins,
      bind_map_left, bind_assoc]
    apply bind_congr
    intro k
    apply bind_congr
    rintro ⟨⟨state,issued⟩,later⟩
    simp [recordPrefixFrom]


omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The sampled issuer key moves before the complete recorded registration
prefix without changing the read log, including on registration abort. -/
theorem publicPrefixKeyed_recorded_reorder (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub)) =ᵈ
      (do let k ← I.keyGen
          let (controlledKeys,reads) ← fixedPublic sha shake (recordPrefix (choose pub))
          match register pub controlledKeys with
          | none => pure (none,reads)
          | some registry => do
            let ((state,issued),later) ← fixedPublic sha shake (recordPrefixFrom
              ((simulateQ (issueStep I k registry schema)
                (pre (I.pk k) registry.publicKey)).run []) reads)
            pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),later)) := by
  let setup := fixedPublic sha shake (recordPrefix (choose pub))
  let tail := fun (z : (Fin controlled → PublicKey) × List PrefixHashRead) (k : I.K) =>
    match register pub z.1 with
    | none => (pure (none,z.2) : ProbComp
        (Option (I.K × PublicPrefix schema I.PK G1 State honest controlled) × List PrefixHashRead))
    | some registry => do
      let ((state,issued),later) ← fixedPublic sha shake (recordPrefixFrom
        ((simulateQ (issueStep I k registry schema)
          (pre (I.pk k) registry.publicKey)).run []) z.2)
      pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),later)
  rw [publicPrefixKeyed_recorded_split]
  rw [fixedPublic_bind]
  have swapAbort : (setup >>= fun z =>
      match register pub z.1 with
      | none => pure (none,z.2)
      | some registry => I.keyGen >>= fun k => tail z k) =ᵈ
      (setup >>= fun z => I.keyGen >>= fun k => tail z k) := by
    apply _root_.EvalDistEq.bind_right
    rintro ⟨controlledKeys,reads⟩
    cases h : register pub controlledKeys with
    | none =>
      simpa only [tail, h] using
        (OracleComp.EvalDistEq.bind_const I.keyGen
          (pure (none,reads) : ProbComp
            (Option (I.K × PublicPrefix schema I.PK G1 State honest controlled) × List PrefixHashRead))).symm
    | some registry => simp only [tail, h, bind_assoc]; exact EvalDistEq.rfl
  have expand : (setup >>= fun z => fixedPublic sha shake
      (match register pub z.1 with
      | none => pure (none,z.2)
      | some registry => do
        let k ← liftComp I.keyGen MixedPublicReads
        let ((state,issued),later) ← recordPrefixFrom
          ((simulateQ (issueStep I k registry schema)
            (pre (I.pk k) registry.publicKey)).run []) z.2
        pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),later))) =
      (setup >>= fun z =>
        match register pub z.1 with
        | none => pure (none,z.2)
        | some registry => I.keyGen >>= fun k => tail z k) := by
    apply bind_congr
    rintro ⟨controlledKeys,reads⟩
    cases h : register pub controlledKeys with
    | none => simp [fixedPublic, fixedMixedShake]
    | some registry =>
      simp only [fixedPublic_bind, fixedPublic_coins, tail, h]
      rfl
  rw [expand]
  exact swapAbort.trans (by simpa only [tail, setup] using
    (OracleComp.EvalDistEq.bind_bind_swap setup I.keyGen tail))


omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- At each fixed issuer key, forwarding through the BBS challenger retains
exactly the registered context and the full pre-nonce public read log. -/
theorem publicPrefixForwardRaw_recorded_key (pub : Fin honest → PublicKey) (k : I.K)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (do let (controlledKeys,reads) ← fixedPublic sha shake (recordPrefix (choose pub))
        match register pub controlledKeys with
        | none => pure (none,reads)
        | some registry => do
          let ((state,issued),later) ← fixedPublic sha shake (recordPrefixFrom
            ((simulateQ (issueStep I k registry schema)
              (pre (I.pk k) registry.publicKey)).run []) reads)
          pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,later)) =
      (fun z => (z.1.1,z.2)) <$>
        fixedPublic sha shake (recordPrefix
          ((simulateQ (issueChallenger I k)
            (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run [])) := by
  rw [publicPrefixForwardRaw_recorded]
  unfold recordPrefix
  rw [recordPrefixFrom_bind, fixedPublic_bind]
  simp only [map_bind, fixedPublic_bind, bind_map_left]
  apply bind_congr
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h, recordPrefixFrom, fixedPublic, fixedMixedShake]
  | some registry =>
    simp only [h, recordPrefixFrom_bind, fixedPublic_bind]
    simp [recordPrefixFrom, fixedPublic, fixedMixedShake]


omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The actual keyed, recorded prefix has the same law as the BBS challenger
prefix with the sampled issuer key attached. This includes every public
pre-nonce read and the complete successful signing history. -/
theorem publicPrefixKeyed_recorded_challenger (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub)) =ᵈ
      (do let k ← I.keyGen
          (fun (z : (Option (PublicPrefix schema I.PK G1 State honest controlled) ×
            List (Fin L → BLSScalar)) × List PrefixHashRead) =>
              (z.1.1.map (fun ctx => (k,ctx)),z.2)) <$>
            fixedPublic sha shake (recordPrefix
              ((simulateQ (issueChallenger I k)
                (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run []))) := by
  have swap := publicPrefixKeyed_recorded_reorder I schema choose pre pub sha shake
  apply swap.trans
  apply _root_.EvalDistEq.bind_right
  intro k
  let attach := fun (z : Option (PublicPrefix schema I.PK G1 State honest controlled) ×
      List PrefixHashRead) => (z.1.map (fun ctx => (k,ctx)),z.2)
  have law := congrArg (fun P => attach <$> P)
    (publicPrefixForwardRaw_recorded_key I schema choose pre pub k sha shake)
  simp only [Functor.map_map, Function.comp_def, attach] at law
  rw [← law]
  simp only [map_bind]
  apply _root_.EvalDistEq.bind_right
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h, attach]
  | some registry =>
    simp only [h, map_bind]
    apply _root_.EvalDistEq.bind_right
    rintro ⟨⟨state,issued⟩,later⟩
    simp [attach]


omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The recorded fixed-key challenger retains the successful signing vector
history jointly with the registered context and every prefix read. -/
theorem publicPrefixForwardRaw_recorded_joint (pub : Fin honest → PublicKey) (k : I.K)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (do let (controlledKeys,reads) ← fixedPublic sha shake (recordPrefix (choose pub))
        match register pub controlledKeys with
        | none => pure ((none,[]),reads)
        | some registry => do
          let ((state,issued),later) ← fixedPublic sha shake (recordPrefixFrom
            ((simulateQ (issueStep I k registry schema)
              (pre (I.pk k) registry.publicKey)).run []) reads)
          pure ((some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
            successfulVectors registry schema issued),later)) =
      fixedPublic sha shake (recordPrefix
        ((simulateQ (issueChallenger I k)
          (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run [])) := by
  rw [publicPrefixForwardRaw_recorded]
  unfold recordPrefix
  rw [recordPrefixFrom_bind, fixedPublic_bind]
  simp only [fixedPublic_bind]
  apply bind_congr
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h, recordPrefixFrom, fixedPublic, fixedMixedShake]
  | some registry =>
    simp only [h, recordPrefixFrom_bind, fixedPublic_bind]
    simp [recordPrefixFrom, fixedPublic, fixedMixedShake]


omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The actual keyed prefix and the BBS challenger agree jointly on the
issuer key, issued records, all recorded public reads, and the complete
successful signing history, including registration aborts. -/
theorem publicPrefixKeyed_recorded_challenger_joint (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (fun z => (keyedIssueSummary I schema z.1,z.2)) <$>
        fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub)) =ᵈ
      (do let k ← I.keyGen
          (fun (z : (Option (PublicPrefix schema I.PK G1 State honest controlled) ×
            List (Fin L → BLSScalar)) × List PrefixHashRead) =>
              ((z.1.1.map (fun ctx => (k,ctx)),z.1.2),z.2)) <$>
            fixedPublic sha shake (recordPrefix
              ((simulateQ (issueChallenger I k)
                (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run []))) := by
  have swap := (publicPrefixKeyed_recorded_reorder I schema choose pre pub sha shake).map
    (fun z => (keyedIssueSummary I schema z.1,z.2))
  simp only [map_bind] at swap
  apply swap.trans
  apply _root_.EvalDistEq.bind_right
  intro k
  let attach := fun (z : (Option (PublicPrefix schema I.PK G1 State honest controlled) ×
      List (Fin L → BLSScalar)) × List PrefixHashRead) =>
      ((z.1.1.map (fun ctx => (k,ctx)),z.1.2),z.2)
  have law := congrArg (fun P => attach <$> P)
    (publicPrefixForwardRaw_recorded_joint I schema choose pre pub k sha shake)
  simp only [Functor.map_map, Function.comp_def, attach] at law
  rw [← law]
  simp only [map_bind]
  apply _root_.EvalDistEq.bind_right
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h, keyedIssueSummary]
  | some registry =>
    simp only [h, map_bind]
    apply _root_.EvalDistEq.bind_right
    rintro ⟨⟨state,issued⟩,later⟩
    simp [keyedIssueSummary, successfulVectors]

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
