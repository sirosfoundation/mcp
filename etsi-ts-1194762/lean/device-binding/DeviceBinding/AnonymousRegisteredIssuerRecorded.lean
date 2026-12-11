-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerKeySwap
import DeviceBinding.AnonymousPrefixBudget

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

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
