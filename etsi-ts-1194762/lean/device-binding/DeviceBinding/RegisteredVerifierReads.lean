-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledReadVerifier

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket

private def verifierExpand (text dst : ByteArray) : OracleComp VerifierReads Nat := do
  let b0 ← VerifierReads.query (.inl (b0Key text dst))
  let b1 ← VerifierReads.query (.inl (blockKey b0.val 1 dst))
  let b2 ← VerifierReads.query (.inl (blockKey (b0.val ^^^ b1.val) 2 dst))
  pure (bbsScalarView (toFieldWord (output b1 b2)))

/-- Compile public reads to the two verifier oracles. A private-coin or signing request
is refused. The existing registered observer provably never takes a refused branch. -/
private def verifierClient {A : Type} (P : OracleComp Client A) : OracleComp VerifierReads (Option A) :=
  OracleComp.recOn (motive := fun _ => OracleComp VerifierReads (Option A)) P
    (fun a => pure (some a)) fun t _ next => match t with
      | .inl _ => pure none
      | .inr (.inl (.inl k)) => VerifierReads.query (.inl k) >>= next
      | .inr (.inl (.inr (dst,text))) => verifierExpand text dst >>= next
      | .inr (.inr k) => VerifierReads.query (.inr k) >>= next

private theorem verifierClient_fixed {A : Type} (P : OracleComp Client A) (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) :
    evalVerifierReads table shake (verifierClient P) =
      simulateQ (r := Option) (fun _ => none) (fixedClient table shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    rcases t with p | ((k | ⟨dst,text⟩) | k)
    · change evalVerifierReads table shake (pure none) = _
      simp [evalVerifierReads,fixedClient,fixedClientImpl,simulateQ_bind]
      rfl
    · change evalVerifierReads table shake (VerifierReads.query (.inl k) >>= fun a => verifierClient (next a)) = _
      simpa only [evalVerifierReads,fixedClient,simulateQ_bind,simulateQ_spec_query,fixedClientImpl,
        pure_bind,simulateQ_pure] using ih (table k)
    · change evalVerifierReads table shake (verifierExpand text dst >>= fun a => verifierClient (next a)) = _
      simpa [evalVerifierReads,fixedClient,fixedClientImpl,simulateQ_bind,simulateQ_spec_query,
        verifierExpand,fixedExpand] using ih (bbsScalarView (toFieldWord (fixedExpand table text dst)))
    · change evalVerifierReads table shake (VerifierReads.query (.inr k) >>= fun a => verifierClient (next a)) = _
      simpa only [evalVerifierReads,fixedClient,simulateQ_bind,simulateQ_spec_query,fixedClientImpl,
        pure_bind,simulateQ_pure] using ih (shake k)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The existing registered verifier's byte-level public reads, including XMD expanded
into its actual three SHA inputs. It receives no signing oracle. -/
noncomputable def registeredVerifierReads (parsed : ParsedBindingTail pg v) (out : Out) :
    OracleComp VerifierReads (Option (InnerDigestNative.Observation Out limbs cfg.reps)) :=
  verifierClient (observe (profile := profile) pg v parsed out)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem registeredVerifierReads_eval (parsed : ParsedBindingTail pg v) (out : Out)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    evalVerifierReads table shake (registeredVerifierReads (profile := profile) pg v parsed out) =
      some (fixedObservation (profile := profile) pg v table shake parsed out) := by
  rw [registeredVerifierReads,verifierClient_fixed,observe_fixed]
  rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
