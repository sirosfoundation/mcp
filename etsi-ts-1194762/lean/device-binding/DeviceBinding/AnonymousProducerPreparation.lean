-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPorts
import DeviceBinding.AnonymousPrefixBudget
import DeviceBinding.AnonymousCollisionRetries

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest controlled L width limbs : Nat} {G1 PK State Nonce : Type}

structure PublicPrefix (schema : Schema L width limbs) (PK G1 State : Type) (honest controlled : Nat) where
  registry : Registry honest controlled
  issuerKey : PK
  domain : BLSScalar
  walletState : State
  issued : List (Issuance registry schema)

variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

/-- The client receives the honest public keys from its challenger. It samples
the independent issuer key locally and uses it only to implement issuance. -/
noncomputable def publicPrefix (pub : Fin honest → PublicKey) :
    OracleComp MixedPublicReads (Option (PublicPrefix schema I.PK G1 State honest controlled)) := do
  let controlledKeys ← chooseControlled pub
  match register pub controlledKeys with
  | none => pure none
  | some registry =>
    let key ← liftComp I.keyGen MixedPublicReads
    let (state, issued) ← (simulateQ (issueStep I key registry schema) (pre (I.pk key) registry.publicKey)).run []
    pure (some ⟨registry,I.pk key,I.dom (I.pk key),state,issued⟩)

def beforeNonceView (s : BeforeNonce schema I.K G1 State honest controlled) :
    PublicPrefix schema I.PK G1 State honest controlled :=
  ⟨s.registry,I.pk s.issuerKey,I.dom (I.pk s.issuerKey),s.walletState,s.issued⟩

/-- Keeping only the public view of the frozen pre-nonce program gives the client
prefix exactly, including all adaptive public reads and registration aborts. -/
theorem publicPrefix_original :
    (Option.map (beforeNonceView I schema)) <$> beforeNonce I schema chooseControlled pre =
      (do let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
          publicPrefix I schema chooseControlled pre (honestPublicKey ∘ keys)) := by
  unfold beforeNonce publicPrefix
  simp only [map_bind]
  apply bind_congr
  intro keys
  apply bind_congr
  intro controlledKeys
  cases h : register (honestPublicKey ∘ keys) controlledKeys with
  | none => rfl
  | some registry =>
    simp only [map_bind, map_pure]
    rfl

private theorem mixedCoinsBudget {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P MixedPublicReads) prefixHashQuery 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [prefixHashQuery])

theorem publicPrefix_budget (pub : Fin honest → PublicKey) (qKeys qIssue : Nat)
    (keyBudget : IsQueryBoundP (chooseControlled pub) prefixHashQuery qKeys)
    (issueBudget : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue) :
    IsQueryBoundP (publicPrefix I schema chooseControlled pre pub) prefixHashQuery (qKeys + qIssue) := by
  unfold publicPrefix
  apply isQueryBoundP_bind keyBudget
  intro controlledKeys _
  split
  · exact isQueryBoundP_pure _ _ _
  · rename_i registry registered
    rw [← Nat.zero_add qIssue]
    apply isQueryBoundP_bind (mixedCoinsBudget _)
    intro key _
    exact isQueryBoundP_bind (m := 0)
      (issuePrefix_budget I key registry schema _ qIssue (issueBudget _ _) []) (fun _ _ => isQueryBoundP_pure _ _ 0)

variable [SampleableType Nonce] (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

/-- The first memoized pass uses the client's actual signing calls. Copies of
their visible replies supply the original snapshot; the nonce is sampled only
after the complete recorded public prefix. -/
noncomputable def prepareView (pub : Fin honest → PublicKey) :
    OracleComp (WalletClient honest)
      (Option (IndexedReplayView schema I.PK Nonce State G1 honest controlled × List PrefixHashRead)) := do
  let (prepared,reads) ← simulateQ mixedWalletPort (recordPrefix (publicPrefix I schema chooseControlled pre pub))
  match prepared with
  | none => pure none
  | some p =>
    let nonce ← simulateQ mixedWalletPort (liftComp ($ᵗ Nonce) MixedPublicReads)
    let (pass,logs) ← walletCopy (indexedTapePass (wallet p.walletState nonce) (Rewinding.fixedTape.empty, fun _ => none))
    let obs ← simulateQ Search.verifierPort (Search.observationRead read profile p.issuerKey nonce pass.1.1)
    let orig : Original schema I.PK Nonce G1 honest controlled :=
      ⟨p.registry, p.issued, p.issuerKey, p.domain, profile, nonce, obs.wire, obs.accepted, logs⟩
    pure (some (⟨orig, p.walletState, pass.1.2, pass.2⟩, reads))

end DeviceBinding.AnonymousEnrollment.MultiUser
