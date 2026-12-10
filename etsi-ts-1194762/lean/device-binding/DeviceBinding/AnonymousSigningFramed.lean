-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSigningTranslation
import DeviceBinding.AnonymousReplayAddressSpace

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A : Type}

/-- Keep the physical labels for every successful query in every phase. -/
def phaseLogs : List ((ByteArray → ByteArray) × Logs honest) → Logs honest → Logs honest
  | [], prior => prior
  | (route,logical) :: rest, prior => phaseLogs rest (translatedLogs route prior logical)

/-- Recursively extend the earlier physical history. The freshness properties
can be established after the client selects its handle and signature. -/
theorem phaseLogs_fresh (phases : List ((ByteArray → ByteArray) × Logs honest)) (prior : Logs honest)
    (who : Fin honest) (target physicalTarget : ByteArray) (sig : Signing.Signature P256Scalar)
    (earlier : Signing.Fresh (prior who) physicalTarget sig)
    (each : ∀ phase ∈ phases, (∀ m, phase.1 m = physicalTarget → m = target) ∧ Signing.Fresh (phase.2 who) target sig) :
    Signing.Fresh (phaseLogs phases prior who) physicalTarget sig := by
  induction phases generalizing prior with
  | nil => exact earlier
  | cons phase rest ih =>
    obtain ⟨addresses,fresh⟩ := each phase List.mem_cons_self
    exact ih _ (translated_fresh _ _ _ _ _ _ _ addresses earlier fresh)
      (fun p h => each p (List.mem_cons_of_mem _ h))

/-- The selected replacement cell can never masquerade as an original
address. This direction includes the case where the selected coordinate is
the target itself. -/
theorem routed_original_preimage (trial : Nat) (selected target msg : ByteArray)
    (eq : routedReplayAddress trial selected msg = replayAddress 0 target) : msg = target := by
  by_cases hit : msg = selected
  · simp only [routedReplayAddress, hit, ite_true] at eq
    exact (Nat.succ_ne_zero trial ((replayAddress_eq_iff _ _ _ _).mp eq).1).elim
  · simp only [routedReplayAddress, hit, ite_false] at eq
    exact ((replayAddress_eq_iff _ _ _ _).mp eq).2

/-- A base-world recovered candidate can be submitted to the ordinary
challenger on its framed original bytes after all physical auxiliary phases. -/
theorem framed_wins (pub : Fin honest → PublicKey) (sha : ByteArray → BindingDigest)
    (original : Logs honest) (phases : List (Nat × ByteArray × Logs honest)) (claim : Candidate honest)
    (baseWin : Wins pub original claim (sha (replayAddress 0 claim.message)))
    (fresh : ∀ phase ∈ phases, Signing.Fresh (phase.2.2 claim.who) claim.message claim.signature) :
    let routed := phases.map fun phase => (routedReplayAddress phase.1 phase.2.1,phase.2.2)
    let physical := phaseLogs routed (translatedLogs (replayAddress 0) (fun _ => []) original)
    Wins pub physical {claim with message := replayAddress 0 claim.message} (sha (replayAddress 0 claim.message)) := by
  intro routed physical
  refine ⟨baseWin.1, phaseLogs_fresh routed _ _ claim.message _ _ ?_ ?_⟩
  · apply translated_fresh _ _ _ _ claim.message _ _
    · exact fun m eq => ((replayAddress_eq_iff _ _ _ _).mp eq).2
    · simp [Signing.Fresh]
    · exact baseWin.2
  · intro p mem
    obtain ⟨phase,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨routed_original_preimage _ _ _,fresh phase h⟩

/-- Transfer a whole locally sampled-SHAKE wallet phase to a virtual SHA
world with its selected address replaced. The client calls only the native
public SHA and physical byte-signing ports. -/
theorem localRun_framed (sha : ByteArray → BindingDigest) (trial : Nat) (selected : ByteArray)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (cache : LocalShakeCache) (prior : Logs honest) :
    let route := routedReplayAddress trial selected
    let virtual := Function.update (fun u => sha (replayAddress 0 u)) selected (sha (replayAddress (trial+1) selected))
    simulateQ (Signing.Table.fixed sha)
      (run keys (simulateQ (translatePort route) (copyRun (localRun P cache) (fun _ => []))) prior) =
      (fun z => (z, translatedLogs route prior z.2)) <$>
        simulateQ (Signing.Table.fixed virtual) (run keys (localRun P cache) (fun _ => [])) := by
  intro route virtual
  have eq : sha ∘ route = virtual := funext (routedReplayAddress_hash sha trial selected)
  rw [← eq, localRun_translated_fixed]

end DeviceBinding.AnonymousEnrollment.MultiUser
