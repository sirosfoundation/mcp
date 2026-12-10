-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollisionMarginal

/-! # Secret-free physical replay continuation -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest controlled L width limbs : Nat} {G1 PK SK Nonce State A : Type}

/-- Inputs available to the replay reduction. The original supplies its public
registry and issuer key, observed bytes, acceptance, and the original physical
logs. The replay has the wallet state, logical transcript and private memo. -/
structure IndexedReplayView (schema : Schema L width limbs) (PK Nonce State G1 : Type)
    (honest controlled : Nat) where
  original : Original schema PK Nonce G1 honest controlled
  walletState : State
  logicalLog : Signing.Log P256Scalar (SignRequest honest)
  memo : IndexedMemo honest

variable {schema : Schema L width limbs}

/-- Project the internal first pass before handing control to the reduction. -/
def IndexedOriginal.replayView (st : IndexedOriginal schema SK PK Nonce State G1 honest controlled) :
    IndexedReplayView schema PK Nonce State G1 honest controlled :=
  ⟨st.original, st.walletState, st.logicalLog, st.memo⟩

private def publicReplayResult
    (out : Option (IndexedOriginal schema SK PK Nonce State G1 honest controlled × (A × Logs honest))) :
    Option (IndexedReplayView schema PK Nonce State G1 honest controlled × (A × Logs honest)) :=
  out.map fun z => (z.1.replayView, z.2)

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (calls : IndexedReplayView schema I.PK Nonce State G1 honest controlled → OracleComp (WalletClient honest) A)

/-- A physical replay on the real frozen first pass. Only the challenger uses its
enrollment secrets to implement the indexed signer. The continuation and result
both carry the restricted replay view. -/
noncomputable def runIndexedReplay :
    ProbComp (Option (IndexedReplayView schema I.PK Nonce State G1 honest controlled × (A × Logs honest))) :=
  publicReplayResult <$> runMixedPublic (replaySuffixAfter
    (prepareIndexedOriginal I schema profile read chooseControlled pre wallet)
    IndexedOriginal.keys (fun st => calls st.replayView)) (fun _ => none)

/-- The retained original in the restricted replay has exactly the frozen law. -/
theorem runIndexedReplay_originalLaw :
    (Option.map (fun z => z.1.original) <$>
      runIndexedReplay I schema profile read chooseControlled pre wallet calls) =ᵈ
      runOriginal I schema profile read chooseControlled pre wallet := by
  have law := replayAfterIndexedOriginal_originalLaw I schema profile read chooseControlled pre wallet
    (fun st => calls st.replayView)
  unfold runIndexedReplay
  rw [Functor.map_map]
  convert law using 1
  congr 1
  funext out
  cases out <;> rfl

/-- A collision at any honest owner costs two possible nonce points per physical
signing call across all owners. The accepted message, digest and K are taken
from the retained original in this same replay experiment. -/
theorem runIndexedReplay_collision (s : Nat)
    (budget : ∀ view, IsQueryBoundP (calls view) (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let out ← runIndexedReplay I schema profile read chooseControlled pre wallet calls}[
      RetainedReplayPoint IndexedReplayView.original out] ≤ s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  have bound := replayAfterIndexedOriginal_collision I schema profile read chooseControlled pre wallet
    (fun st => calls st.replayView) s (fun st => budget st.replayView)
  simp only [runIndexedReplay, prEvent_norm]
  apply le_trans _ bound
  apply prEvent_mono_of_support
  rintro (_ | ⟨st, reply, logs⟩) _ seen
  · exact seen
  · exact seen

end DeviceBinding.AnonymousEnrollment
