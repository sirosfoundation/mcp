-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPorts

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

set_option maxRecDepth 8192

variable {honest : Nat} {A : Type}

/-- Relabel the SHA and byte-signing ports of a public client together.
Its random coins and the handle selected on each signing call are preserved. -/
def translatePort (label : ByteArray → ByteArray) : QueryImpl (Ports honest) (OracleComp (Ports honest))
  | .inl (.inl n) => (Ports honest).query (.inl (.inl n))
  | .inl (.inr (who,msg)) => (Ports honest).query (.inl (.inr (who,label msg)))
  | .inr msg => (Ports honest).query (.inr (label msg))

/-- Keep the physical history that predates the translated phase and append
each translated successful signature in order at its actual handle. -/
def translatedLogs (label : ByteArray → ByteArray) (prior virtual : Logs honest) : Logs honest :=
  fun i => prior i ++ (virtual i).map (fun e => (label e.1,e.2))

private theorem translated_record (label : ByteArray → ByteArray) (prior virtual : Logs honest)
    (who : Fin honest) (msg : ByteArray) (r : Option (Signing.Signature P256Scalar)) :
    (translatedLogs label prior virtual).record who (label msg) r =
      translatedLogs label prior (virtual.record who msg r) := by
  funext i
  by_cases same : i = who
  · subst i
    cases r <;> simp [translatedLogs, Logs.record, Signing.advanceLog, List.append_assoc]
  · simp [translatedLogs, Logs.record, Function.update_of_ne same]

private theorem nativeMap {B : Type} (keys : Fin honest → EnrollmentSecret) (f : A → B)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) :
    run keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> run keys P logs := by
  simp only [run, simulateQ_map, StateT.run_map]

private theorem translated_step (label : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (q : (Ports honest).Domain) (prior virtual : Logs honest) :
    simulateQ (Signing.Table.fixed sha)
      (run keys (simulateQ (translatePort label) ((copyStep q).run virtual)) (translatedLogs label prior virtual)) =
    (fun z => (z, translatedLogs label prior z.2)) <$>
      simulateQ (Signing.Table.fixed (sha ∘ label)) ((step keys q).run virtual) := by
  change simulateQ _ (run keys (simulateQ _ ((fun r => (r, updated virtual q r)) <$>
    ((Ports honest).query q : OracleComp (Ports honest) _))) _) = _
  rw [simulateQ_map, nativeMap]
  rcases q with (n | ⟨who,msg⟩) | msg
  all_goals simp only [run, StateT.run, step, simulateQ_map, simulateQ_spec_query,
    translatePort, updated, answer, raw, simulateQ_bind, Signing.Table.fixed,
    pure_bind, Functor.map_map, map_pure, Function.comp_apply]
  simp only [Signing.simulateQ_fixed_liftCoins, translated_record]
  rfl

/-- Exact joint fixed-SHA law for arbitrary adaptive clients. The returned
copy uses the wallet's original byte labels. The challenger holds the whole
physical prefix plus translated successful requests. No key or digest-level
signing operation is supplied to the translated client. -/
theorem translated_fixed (label : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A) (prior virtual : Logs honest) :
    simulateQ (Signing.Table.fixed sha)
      (run keys (simulateQ (translatePort label) (copyRun P virtual)) (translatedLogs label prior virtual)) =
    (fun z => (z, translatedLogs label prior z.2)) <$>
      simulateQ (Signing.Table.fixed (sha ∘ label)) (run keys P virtual) := by
  induction P using OracleComp.inductionOn generalizing virtual with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [copyRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rw [run_bind, simulateQ_bind, translated_step, bind_map_left, run_bind, simulateQ_bind, map_bind]
    simp only [run, simulateQ_spec_query] at ih ⊢
    exact bind_congr fun z => ih z.1 z.2

/-- Any memo or padded schedule in the wallet stays inside the compiled
client. Only physical ports left after memoization and XMD expansion are
translated. The SHAKE cache and the wallet result may both be observed. -/
theorem localRun_translated_fixed (label : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (cache : LocalShakeCache) (prior : Logs honest) :
    simulateQ (Signing.Table.fixed sha)
      (run keys (simulateQ (translatePort label) (copyRun (localRun P cache) (fun _ => []))) prior) =
    (fun z => (z, translatedLogs label prior z.2)) <$>
      simulateQ (Signing.Table.fixed (sha ∘ label)) (run keys (localRun P cache) (fun _ => [])) := by
  have empty : translatedLogs label prior (fun _ => []) = prior := by
    funext i
    simp [translatedLogs]
  simpa only [empty] using
    translated_fixed label sha keys (localRun P cache) prior (fun _ => [])

/-- Each paid signing call forwards once, including auxiliary trials. A
memo hit does not reach this layer; a refusal still consumes one call. -/
theorem translated_signBudget (label : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (virtual : Logs honest) (s : Nat) (budget : IsQueryBoundP P (fun q => nativeSignCost q = true) s) :
    IsQueryBoundP (simulateQ (translatePort label) (copyRun P virtual)) (fun q => nativeSignCost q = true) s := by
  refine IsQueryBoundP.simulateQ_of_step (copyRun_budget P virtual nativeSignCost s budget) (fun q _ => ?_) (fun q free => ?_)
  · rcases q with (n | ⟨i,m⟩) | m <;> exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · rcases q with (n | ⟨i,m⟩) | m <;> exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (free h).elim)

/-- Extend a whole physical history with one phase of successful queries.
Different phases may use different routings, and the handle and candidate
signature may be selected after all phases have finished. -/
theorem translated_fresh (label : ByteArray → ByteArray) (prior virtual : Logs honest)
    (who : Fin honest) (target physicalTarget : ByteArray) (sig : Signing.Signature P256Scalar)
    (preimage : ∀ m, label m = physicalTarget → m = target)
    (earlier : Signing.Fresh (prior who) physicalTarget sig)
    (later : Signing.Fresh (virtual who) target sig) :
    Signing.Fresh (translatedLogs label prior virtual who) physicalTarget sig := by
  rintro ⟨e,mem,eq,reflSig⟩
  rcases List.mem_append.mp mem with old | newMem
  · exact earlier ⟨e,old,eq,reflSig⟩
  · obtain ⟨entry,inLog,rfl⟩ := List.mem_map.mp newMem
    exact later ⟨entry,inLog,preimage entry.1 eq,reflSig⟩

/-- The reduction submits the original framed bytes to the genuine challenger.
The digest checked here is the original physical SHA answer at those bytes. -/
theorem translated_wins (pub : Fin honest → PublicKey) (label : ByteArray → ByteArray)
    (prior virtual : Logs honest) (claim : Candidate honest) (physicalTarget : ByteArray)
    (digest : BindingDigest) (preimage : ∀ m, label m = physicalTarget → m = claim.message)
    (earlier : Signing.Fresh (prior claim.who) physicalTarget claim.signature)
    (won : Wins pub virtual claim digest) :
    Wins pub (translatedLogs label prior virtual) {claim with message := physicalTarget} digest :=
  ⟨won.1, translated_fresh label prior virtual claim.who claim.message physicalTarget claim.signature
    preimage earlier won.2⟩

end DeviceBinding.AnonymousEnrollment.MultiUser
