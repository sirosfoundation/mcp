-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayExternal
import DeviceBinding.SharedShaTargetOracle
import DeviceBinding.CanonicalKeyAverage

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500

abbrev TargetPhysical := TargetPort + (ByteArray →ₒ Option (Signing.Signature P256Scalar))

private def targetPhysical {A : Type} (P : OracleComp TargetPort A) : OracleComp TargetPhysical A :=
  Signing.ReplayAuxiliary.embed P

/-- Route the actual public raw queries through the XMD target simulator.
The ECDSA operation remains a physical request on its original bytes. An
XMD failure ends this computation at its actual virtual table snapshot. -/
noncomputable def targetPhysicalClient {A : Type} (classify : B0Classifier) (P : OracleComp PublicPhysical A) :
    Cache → OracleComp TargetPhysical (Option A × Cache) :=
  OracleComp.recOn (motive := fun _ => Cache → OracleComp TargetPhysical (Option A × Cache)) P
    (fun a table => pure (some a, table)) fun t _ resume table => match t with
      | .inl (.inl n) => do
        let coin ← TargetPhysical.query (.inl (.inl n))
        resume coin table
      | .inl (.inr msg) => do
        let signature ← TargetPhysical.query (.inr msg)
        resume signature table
      | .inr key => do
        let (word, table) ← targetPhysical (targetClient classify (raw key) table)
        match word with
        | none => pure (none, table)
        | some digest => resume digest table

theorem targetPhysical_sign {A : Type} (classify : B0Classifier) (msg : ByteArray)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A) (table : Cache) :
    targetPhysicalClient classify ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) table =
      ((TargetPhysical.query (.inr msg) : OracleComp TargetPhysical _) >>= fun signature =>
        targetPhysicalClient classify (next signature) table) := rfl

theorem targetPhysical_sha {A : Type} (classify : B0Classifier) (key : ByteArray)
    (next : BindingDigest → OracleComp PublicPhysical A) (table : Cache) :
    targetPhysicalClient classify ((PublicPhysical.query (.inr key) : OracleComp PublicPhysical _) >>= next) table =
      (do
        let (word, table) ← targetPhysical (targetClient classify (raw key) table)
        match word with
        | none => pure (none, table)
        | some digest => targetPhysicalClient classify (next digest) table) := rfl

/-- Cached direct queries resume the real signing client without an external
target call or any change to the virtual raw snapshot. -/
theorem targetPhysical_sha_cached {A : Type} (classify : B0Classifier) (key : ByteArray)
    (next : BindingDigest → OracleComp PublicPhysical A) (table : Cache) (word : BindingDigest)
    (unmarked : classify key = none) (held : table key = some word) :
    targetPhysicalClient classify ((PublicPhysical.query (.inr key) : OracleComp PublicPhysical _) >>= next) table =
      targetPhysicalClient classify (next word) table := by
  have hit := targetClient_direct_cached classify key (fun answer => pure answer) table word unmarked held
  have hs : targetClient classify (raw key) table = pure (some word, table) := by
    have hp : targetClient classify (pure word : OracleComp Raw BindingDigest) table = pure (some word, table) := rfl
    simpa only [bind_pure, hp] using hit
  rw [targetPhysical_sha, hs]
  rfl

/-- When a real signing message is already a held direct SHA cell, a virtual
lookup of its digest may precede the real signing call without changing the
snapshot or adding target queries. To score that signing reply with this
digest, it must also equal the immutable challenger's digest at `msg`. -/
theorem targetPhysical_sign_cached_digest {A : Type} (classify : B0Classifier) (msg : ByteArray)
    (next : BindingDigest → Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A)
    (table : Cache) (word : BindingDigest) (unmarked : classify msg = none) (held : table msg = some word) :
    targetPhysicalClient classify (do
      let digest ← (PublicPhysical.query (.inr msg) : OracleComp PublicPhysical BindingDigest)
      let signature ← (PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _)
      next digest signature) table = (do
        let signature ← (TargetPhysical.query (.inr msg) : OracleComp TargetPhysical _)
        targetPhysicalClient classify (next word signature) table) := by
  rw [targetPhysical_sha_cached classify msg _ table word unmarked held, targetPhysical_sign]

private theorem targetPhysical_signFree {A : Type} (P : OracleComp TargetPort A) :
    IsQueryBoundP (targetPhysical P) (fun t => t.isRight = true) 0 := by
  unfold targetPhysical Signing.ReplayAuxiliary.embed
  apply isQueryBoundP_simulateQ_zero
  intro t
  exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)

/-- Neither target draws, XMD table programming nor failed queries can
create an ECDSA request. The bound covers all resumed branches. -/
theorem targetPhysicalClient_signBudget {A : Type} (classify : B0Classifier) (P : OracleComp PublicPhysical A)
    (table : Cache) (q : Nat) (h : IsQueryBoundP P (fun t => publicPhysicalSignCost t = true) q) :
    IsQueryBoundP (targetPhysicalClient classify P table) (fun t => t.isRight = true) q := by
  induction P using OracleComp.inductionOn generalizing table q with
  | pure out => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with (n | msg) | key
    · change IsQueryBoundP ((TargetPhysical.query (.inl (.inl n)) : OracleComp TargetPhysical _) >>= fun coin =>
        targetPhysicalClient classify (next coin) table) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp), fun coin => ?_⟩
      have hnext := h.2 coin
      change IsQueryBoundP (next coin) (fun u => publicPhysicalSignCost u = true) q at hnext
      exact ih coin table q hnext
    · rw [targetPhysical_sign, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr (h.1.resolve_left (by simp [publicPhysicalSignCost])), fun reply => ?_⟩
      have hnext := h.2 reply
      change IsQueryBoundP (next reply) (fun u => publicPhysicalSignCost u = true) (q - 1) at hnext
      exact ih reply table (q - 1) hnext
    · rw [targetPhysical_sha]
      rw [← Nat.zero_add q]
      refine isQueryBoundP_bind (n := 0) (m := q) (targetPhysical_signFree _) (fun z _ => ?_)
      rcases z with ⟨(_ | answer), table'⟩
      · exact isQueryBoundP_pure _ _ _
      · have hnext := h.2 answer
        change IsQueryBoundP (next answer) (fun u => publicPhysicalSignCost u = true) q at hnext
        exact ih answer table' q hnext

def physicalTargetRequest : TargetPhysical.Domain → Prop
  | .inl t => chargedTarget t
  | .inr _ => False

instance : DecidablePred physicalTargetRequest := fun t => by
  cases t <;> unfold physicalTargetRequest <;> infer_instance

private theorem targetPhysical_wordBudget {A : Type} (P : OracleComp TargetPort A) (q : Nat)
    (h : IsQueryBoundP P chargedTarget q) : IsQueryBoundP (targetPhysical P) physicalTargetRequest q := by
  unfold targetPhysical Signing.ReplayAuxiliary.embed
  refine h.simulateQ_of_step ?_ ?_
  · intro t _
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro t ht
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun hp => (ht hp).elim)

/-- In the joint external experiment, physical signing contributes no extra
XMD target request and each public SHA call contributes at most one. -/
theorem targetPhysicalClient_wordBudget {A : Type} (classify : B0Classifier) (P : OracleComp PublicPhysical A)
    (table : Cache) (q : Nat) (h : IsQueryBoundP P publicShaRequest q) :
    IsQueryBoundP (targetPhysicalClient classify P table) physicalTargetRequest q := by
  induction P using OracleComp.inductionOn generalizing table q with
  | pure out => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with (n | msg) | key
    · change IsQueryBoundP ((TargetPhysical.query (.inl (.inl n)) : OracleComp TargetPhysical _) >>= fun coin =>
        targetPhysicalClient classify (next coin) table) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [physicalTargetRequest, chargedTarget]), fun coin => ih coin table q (h.2 coin)⟩
    · rw [targetPhysical_sign, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [physicalTargetRequest]), fun reply => ih reply table q (h.2 reply)⟩
    · rw [targetPhysical_sha]
      have hpos : 0 < q := h.1.resolve_left (by simp [publicShaRequest])
      have hn : 1 + (q - 1) = q := by omega
      rw [← hn]
      have hRaw : IsQueryBoundP (raw key) rawShaQuery 1 :=
        (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
      refine isQueryBoundP_bind (targetPhysical_wordBudget _ 1 (targetClient_queryBound classify _ 1 hRaw table))
        (fun z _ => ?_)
      rcases z with ⟨(_ | answer), table'⟩
      · exact isQueryBoundP_pure _ _ _
      · exact ih answer table' (q - 1) (h.2 answer)

/-- The simulator-facing version of the public-key-only late adversary. Its
two outer interfaces supply XMD target words and chronological ECDSA replies. -/
noncomputable def externalTargetAdversary (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) (table : Cache) :
    OracleComp TargetPhysical (Option (ByteArray × Signing.Signature P256Scalar) × Cache) :=
  targetPhysicalClient readAuthenticationB0 (externalLateAdversary shake client fallback Q) table

theorem externalTargetAdversary_wordBudget (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (table : Cache) (Q : P256Point) (qOriginal qReplay : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound (client.original Q) clientShaCharge qOriginal)
    (hReplay : ∀ st, PFunctor.FreeM.IsChargeBound (client.replays Q st) clientShaCharge qReplay) :
    IsQueryBoundP (externalTargetAdversary shake client fallback Q table) physicalTargetRequest (qOriginal + qReplay) :=
  targetPhysicalClient_wordBudget _ _ _ _
    (externalLateAdversary_shaBudget shake client fallback Q qOriginal qReplay hOriginal hReplay)

/-- Fix the external XMD target replies without resolving any ECDSA request. -/
def resolveTargets (targets : TargetKey → Word48) : QueryImpl TargetPhysical (OracleComp Physical)
  | .inl (.inl n) => Physical.query (.inl n)
  | .inl (.inr key) => pure (targets key)
  | .inr message => Physical.query (.inr message)

theorem resolveTargets_signBudget {A : Type} (targets : TargetKey → Word48)
    (P : OracleComp TargetPhysical A) (q : Nat) (h : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (simulateQ (resolveTargets targets) P) (fun t => t.isRight = true) q := by
  refine h.simulateQ_of_step ?_ ?_
  · intro t ht
    rcases t with (n | key) | msg <;> simp at ht
    exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
  · intro t ht
    rcases t with (n | key) | msg
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · exact isQueryBoundP_pure _ _ _
    · exact (ht rfl).elim

/-- A standard chosen-message adversary after fixing target XMD. Only the
private simulator coins and real signing oracle remain open. -/
noncomputable def fixedTargetSigningAdversary (targets : TargetKey → Word48) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    OracleComp Physical (ByteArray × Signing.Signature P256Scalar) :=
  (fun result => result.1.getD (fallback, (0, 0))) <$>
    simulateQ (resolveTargets targets) (externalTargetAdversary shake client fallback Q table)

theorem fixedTargetSigningAdversary_signBudget (targets : TargetKey → Word48) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) (qOriginal qReplay : Nat)
    (hOriginal : IsQueryBoundP (client.original Q) (fun t => physicalSignCost t = true) qOriginal)
    (hReplay : ∀ st, IsQueryBoundP (client.replays Q st) (fun t => physicalSignCost t = true) qReplay) :
    IsQueryBoundP (fixedTargetSigningAdversary targets shake client fallback table Q)
      (fun t => t.isRight = true) (qOriginal + qReplay) := by
  rw [fixedTargetSigningAdversary, isQueryBoundP_map_iff]
  apply resolveTargets_signBudget
  exact targetPhysicalClient_signBudget _ _ _ _
    (externalLateAdversary_signBudget shake client fallback Q qOriginal qReplay hOriginal hReplay)

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Observe the joint target program after resolving its XMD function. Each
actual signing reply and the chronological log come from one immutable
ECDSA challenger. The simulator retains its separate raw cache. -/
noncomputable def runTargetPhysical {A : Type} (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp TargetPhysical A) (log : SigningLog) : ProbComp (A × SigningLog) :=
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ physicalSha) secret) (simulateQ (resolveTargets targets) P)).run log

open Classical in
/-- Score the actual optional candidate against the immutable challenger's
digest and complete physical log, treating a failed simulator as a loss. -/
noncomputable def targetStrongTrial (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache)
    (secret : P256Scalar) : ProbComp Bool := do
  let ((candidate, _), log) ← runTargetPhysical targets physicalSha secret
    (externalTargetAdversary shake client fallback (secret • p256Generator) table) []
  pure (match candidate with
    | none => false
    | some (msg, signature) => decide (Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator)
        (InnerDigestSigning.p256Representative ∘ physicalSha) log msg signature))

/-- The actual target candidate and chronological log have the score of the
named randomized-ECDSA strong game. A zero-signature fallback loses. -/
theorem targetStrongTrial_eq (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache)
    (secret : P256Scalar) :
    targetStrongTrial targets physicalSha shake client fallback table secret =
      Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ physicalSha)
        (fixedTargetSigningAdversary targets shake client fallback table) secret := by
  classical
  simp only [targetStrongTrial, Signing.strongForgeTrial, fixedTargetSigningAdversary, runTargetPhysical,
    simulateQ_map, StateT.run_map, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨⟨candidate, snap⟩, log⟩
  cases candidate with
  | none => simp [Signing.StrongWin, SignatureValid]
  | some candidate => cases candidate; rfl

theorem targetStrongExperiment_eq (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache) :
    Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ physicalSha)
      (fixedTargetSigningAdversary targets shake client fallback table) =
      (Signing.sampleSigningKey P256Scalar >>= fun secret =>
        targetStrongTrial targets physicalSha shake client fallback table secret.val) := by
  rw [Signing.strongForgeExperiment_eq]
  exact bind_congr fun secret => (targetStrongTrial_eq targets physicalSha shake client fallback table secret.val).symm

end DeviceBinding.SharedShaReplay
