-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentGame
import DeviceBinding.AuxiliaryBbsSeeds

/-! # Public reads before the anonymous verifier nonce -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Every raw public hash read costs one, whether or not its cell was already
populated. Private coins and issuer signing calls cost zero. -/
def prefixHashQuery : MixedPublicReads.Domain → Prop
  | .inl (.inl _) => False
  | _ => True

instance : DecidablePred prefixHashQuery
  | .inl (.inl _) => isFalse id
  | .inl (.inr _) | .inr _ => isTrue True.intro

def issuePrefixHashQuery {honest controlled L : Nat} :
    (IssueClient honest controlled L Unit).Domain → Prop
  | .inl q => prefixHashQuery q
  | .inr _ => False

instance {honest controlled L : Nat} :
    DecidablePred (issuePrefixHashQuery (honest := honest) (controlled := controlled) (L := L))
  | .inl q => inferInstanceAs (Decidable (prefixHashQuery q))
  | .inr _ => isFalse id

/-- The two public ports have separate address spaces and different answers. -/
inductive PrefixHashRead
  | sha (address : ByteArray) (reply : BindingDigest)
  | shake (address : ByteArray) (reply : Prefix128)

namespace PrefixHashRead

/-- Read the latest reply at a physical SHA address in the captured prefix. -/
def shaAt (addr : ByteArray) : List PrefixHashRead → Option BindingDigest
  | [] => none
  | .sha k w :: more => if addr = k then some w else shaAt addr more
  | .shake _ _ :: more => shaAt addr more

/-- Read the latest reply at a physical SHAKE address in the captured prefix. -/
def shakeAt (addr : ByteArray) : List PrefixHashRead → Option Prefix128
  | [] => none
  | .sha _ _ :: more => shakeAt addr more
  | .shake k w :: more => if addr = k then some w else shakeAt addr more

theorem shaAt_mem {addr : ByteArray} {reply : BindingDigest} {reads : List PrefixHashRead}
    (hit : shaAt addr reads = some reply) : .sha addr reply ∈ reads := by
  induction reads with
  | nil => simp [shaAt] at hit
  | cons h t ih =>
    cases h with
    | sha key word =>
      simp only [shaAt] at hit
      split at hit
      · rename_i eq
        subst key
        cases Option.some.inj hit
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hit)
    | shake _ _ => exact List.mem_cons_of_mem _ (ih hit)

theorem shakeAt_mem {addr : ByteArray} {reply : Prefix128} {reads : List PrefixHashRead}
    (hit : shakeAt addr reads = some reply) : .shake addr reply ∈ reads := by
  induction reads with
  | nil => simp [shakeAt] at hit
  | cons h t ih =>
    cases h with
    | sha _ _ => exact List.mem_cons_of_mem _ (ih hit)
    | shake key word =>
      simp only [shakeAt] at hit
      split at hit
      · rename_i eq
        subst key
        cases Option.some.inj hit
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hit)

def bbsFirstAt (reads : List PrefixHashRead) (seed : BindingDigest) : Option BindingDigest :=
  shaAt (blockKey seed.val 1 bbsTag) reads

def shakeRootAt (reads : List PrefixHashRead) (root : BindingDigest) : Option Prefix128 :=
  shakeAt (ShakeProjection.address root) reads

end PrefixHashRead

def recordPrefixRead (q : MixedPublicReads.Domain) (r : MixedPublicReads.Range q)
    (log : List PrefixHashRead) : List PrefixHashRead :=
  match q, r with
  | .inl (.inl _), _ => log
  | .inl (.inr k), w => .sha k w :: log
  | .inr k, w => .shake k w :: log

private def recordPrefixStep :
    QueryImpl MixedPublicReads (StateT (List PrefixHashRead) (OracleComp MixedPublicReads)) :=
  fun q log => (fun r => (r, recordPrefixRead q r log)) <$> MixedPublicReads.query q

/-- Continue recording physical public reads after an existing log. -/
def recordPrefixFrom {A : Type} (P : OracleComp MixedPublicReads A) (log : List PrefixHashRead) :
    OracleComp MixedPublicReads (A × List PrefixHashRead) :=
  (simulateQ recordPrefixStep P).run log

/-- Keep a reverse chronological account of exactly the public reads.
Every query is still made on its original oracle port. -/
def recordPrefix {A : Type} (P : OracleComp MixedPublicReads A) :
    OracleComp MixedPublicReads (A × List PrefixHashRead) :=
  recordPrefixFrom P []

theorem recordPrefixFrom_query {A : Type} (q : MixedPublicReads.Domain)
    (cont : MixedPublicReads.Range q → OracleComp MixedPublicReads A) (log : List PrefixHashRead) :
    recordPrefixFrom (MixedPublicReads.query q >>= cont) log =
      (MixedPublicReads.query q : OracleComp MixedPublicReads (MixedPublicReads.Range q)) >>= fun r =>
        recordPrefixFrom (cont r) (recordPrefixRead q r log) := by
  simp only [recordPrefixFrom, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change (((fun r => (r, recordPrefixRead q r log)) <$>
    (MixedPublicReads.query q : OracleComp MixedPublicReads (MixedPublicReads.Range q))) >>= _) = _
  rw [bind_map_left]

private theorem recordPrefix_forget_from {A : Type} (P : OracleComp MixedPublicReads A)
    (log : List PrefixHashRead) :
    Prod.fst <$> (simulateQ recordPrefixStep P).run log = P := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => simp
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    exact bind_congr fun r => ih _ _

theorem recordPrefix_forget {A : Type} (P : OracleComp MixedPublicReads A) :
    Prod.fst <$> recordPrefix P = P :=
  recordPrefix_forget_from P []

private theorem recordPrefix_length_from {A : Type} (P : OracleComp MixedPublicReads A)
    (q : Nat) (budget : IsQueryBoundP P prefixHashQuery q) (log : List PrefixHashRead)
    {out : A × List PrefixHashRead} (seen : out ∈ support ((simulateQ recordPrefixStep P).run log)) :
    out.2.length ≤ log.length + q := by
  induction P using OracleComp.inductionOn generalizing q log with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    rw [seen]
    change log.length ≤ log.length + q
    omega
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at seen
    obtain ⟨step, hStep, reached⟩ := seen
    change step ∈ support ((fun r => (r, recordPrefixRead t r log)) <$>
      (MixedPublicReads.query t : OracleComp MixedPublicReads (MixedPublicReads.Range t))) at hStep
    rw [support_map] at hStep
    obtain ⟨r, _, rfl⟩ := hStep
    have h := ih r _ (budget.2 r) (recordPrefixRead t r log) reached
    rcases t with (n | k) | k
    · rw [ite_eq_right (show ¬ prefixHashQuery (.inl (.inl n)) from id)] at h
      exact h
    · rw [ite_eq_left (show prefixHashQuery (.inl (.inr k)) from trivial)] at h
      simp only [recordPrefixRead, List.length_cons] at h
      have positive := budget.1.resolve_left (by simp [prefixHashQuery])
      omega
    · rw [ite_eq_left (show prefixHashQuery (.inr k) from trivial)] at h
      simp only [recordPrefixRead, List.length_cons] at h
      have positive := budget.1.resolve_left (by simp [prefixHashQuery])
      omega

theorem recordPrefix_length {A : Type} (P : OracleComp MixedPublicReads A)
    (q : Nat) (budget : IsQueryBoundP P prefixHashQuery q)
    {out : A × List PrefixHashRead} (seen : out ∈ support (recordPrefix P)) :
    out.2.length ≤ q := by
  simpa only [List.length_nil, Nat.zero_add] using recordPrefix_length_from P q budget [] seen

variable {honest controlled L width limbs : Nat} {G1 State : Type}

private theorem liftCoins_budget {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P MixedPublicReads) prefixHashQuery 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [prefixHashQuery])

/-- Forwarding issuance to the registered issuer preserves the hash budget.
The branch which checks and signs a credential makes no public call. -/
theorem issuePrefix_budget (I : Issuer BLSScalar G1 L) (key : I.K)
    (registry : Registry honest controlled) (schema : Schema L width limbs)
    (P : OracleComp (IssueClient honest controlled L G1) State) (q : Nat)
    (budget : IsQueryBoundP P issuePrefixHashQuery q) (issued : List (Issuance registry schema)) :
    IsQueryBoundP ((simulateQ (issueStep I key registry schema) P).run issued) prefixHashQuery q := by
  induction P using OracleComp.inductionOn generalizing q issued with
  | pure _ => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases t with
    | inl t =>
      simp only [issueStep, StateT.run_lift, bind_assoc, pure_bind]
      by_cases counts : prefixHashQuery t
      · have positive := budget.1.resolve_left (fun hn => hn counts)
        have splitQ : 1 + (q - 1) = q := by omega
        conv_rhs => rw [← splitQ]
        apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        intro r _
        have nextBudget := budget.2 r
        rw [ite_eq_left (show issuePrefixHashQuery (.inl t) from counts)] at nextBudget
        exact ih r _ nextBudget issued
      · rw [← Nat.zero_add q]
        apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (fun h => (counts h).elim))
        intro r _
        have nextBudget := budget.2 r
        rw [ite_eq_right (show ¬ issuePrefixHashQuery (.inl t) from counts)] at nextBudget
        exact ih r _ nextBudget issued
    | inr request =>
      obtain ⟨owner, messages⟩ := request
      have nextBudget (r : Option (G1 × BLSScalar)) :
          IsQueryBoundP (cont r) issuePrefixHashQuery q := by
        have law := budget.2 r
        rwa [ite_eq_right (show ¬ issuePrefixHashQuery (.inr (owner, messages)) from id)] at law
      simp only [issueStep]
      split
      · simp only [StateT.run_pure, pure_bind]
        exact ih none _ (nextBudget none) issued
      · split
        · simp only [StateT.run_pure, pure_bind]
          exact ih none _ (nextBudget none) issued
        · rename_i entry _ signature _
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact ih (some signature) _ (nextBudget (some signature)) _

/-- Game state after honest keys, the adaptive registration call, and issuance.
The independent request nonce is sampled only after this state is returned. -/
structure BeforeNonce (schema : Schema L width limbs) (SK G1 State : Type)
    (honest controlled : Nat) where
  secrets : Fin honest → EnrollmentSecret
  registry : Registry honest controlled
  issuerKey : SK
  walletState : State
  issued : List (Issuance registry schema)

variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

/-- The actual prefix of the anonymous game, stopping before its nonce. -/
noncomputable def beforeNonce :
    OracleComp MixedPublicReads (Option (BeforeNonce schema I.K G1 State honest controlled)) := do
  let secrets ← liftComp (sampleHonestKeys honest) MixedPublicReads
  let honestKeys := honestPublicKey ∘ secrets
  let controlledKeys ← chooseControlled honestKeys
  match register honestKeys controlledKeys with
  | none => pure none
  | some registry =>
    let key ← liftComp I.keyGen MixedPublicReads
    let (state, issued) ← (simulateQ (issueStep I key registry schema) (pre (I.pk key) registry.publicKey)).run []
    pure (some ⟨secrets, registry, key, state, issued⟩)

theorem beforeNonce_budget (qKeys qIssue : Nat)
    (keyBudget : ∀ keys, IsQueryBoundP (chooseControlled keys) prefixHashQuery qKeys)
    (issueBudget : ∀ pk keys, IsQueryBoundP (pre pk keys) issuePrefixHashQuery qIssue) :
    IsQueryBoundP (beforeNonce I schema chooseControlled pre) prefixHashQuery (qKeys + qIssue) := by
  unfold beforeNonce
  rw [← Nat.zero_add (qKeys + qIssue)]
  apply isQueryBoundP_bind (liftCoins_budget _)
  intro secrets _
  apply isQueryBoundP_bind (keyBudget _)
  intro controlledKeys _
  split
  · exact isQueryBoundP_pure _ _ _
  · rename_i registry registered
    rw [← Nat.zero_add qIssue]
    apply isQueryBoundP_bind (liftCoins_budget _)
    intro key _
    rw [← Nat.add_zero qIssue]
    apply isQueryBoundP_bind (issuePrefix_budget I key registry schema _ qIssue (issueBudget _ _) [])
    intro reply _
    exact isQueryBoundP_pure _ _ _

/-- The whole pinned history of the registered pre-nonce prefix is bounded
even when the controlled keys and issuer requests depend on preceding replies. -/
theorem beforeNonce_record_length (qKeys qIssue : Nat)
    (keyBudget : ∀ keys, IsQueryBoundP (chooseControlled keys) prefixHashQuery qKeys)
    (issueBudget : ∀ pk keys, IsQueryBoundP (pre pk keys) issuePrefixHashQuery qIssue)
    {out : Option (BeforeNonce schema I.K G1 State honest controlled) × List PrefixHashRead}
    (seen : out ∈ support (recordPrefix (beforeNonce I schema chooseControlled pre))) :
    out.2.length ≤ qKeys + qIssue :=
  recordPrefix_length _ _ (beforeNonce_budget I schema chooseControlled pre qKeys qIssue keyBudget issueBudget) seen

variable {Nonce : Type} [SampleableType Nonce]
variable (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

/-- The retained wallet and verifier from a fixed completed prefix and nonce. -/
noncomputable def originalAfterNonce
    (s : BeforeNonce schema I.K G1 State honest controlled) (nonce : Nonce) :
    OracleComp MixedPublicReads (Original schema I.PK Nonce G1 honest controlled) := do
  let (presentation, logs) ← runWallet s.secrets (wallet s.walletState nonce) (fun _ => [])
  let view ← runReader (read profile (I.pk s.issuerKey) nonce presentation)
  let accepted ← match view with
    | none => pure none
    | some seen => do
      let digest ← MixedPublicReads.query (.inl (.inr seen.target.message))
      pure (some ⟨seen, digest⟩)
  pure ⟨s.registry, s.issued, I.pk s.issuerKey, I.dom (I.pk s.issuerKey), profile,
    nonce, presentation, accepted, logs⟩

/-- Attach the actual prefix reads to the frozen original. No query is added
between the completion of issuance and the independent nonce draw. -/
noncomputable def prefixRecordedOriginal :
    OracleComp MixedPublicReads (Option (Original schema I.PK Nonce G1 honest controlled) × List PrefixHashRead) := do
  let (out, reads) ← recordPrefix (beforeNonce I schema chooseControlled pre)
  match out with
  | none => pure (none, reads)
  | some s => do
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    let original ← originalAfterNonce I schema profile read wallet s nonce
    pure (some original, reads)

theorem prefixRecordedOriginal_forget :
    Prod.fst <$> prefixRecordedOriginal I schema chooseControlled pre profile read wallet =
      originalRun I schema profile read chooseControlled pre wallet := by
  let next : Option (BeforeNonce schema I.K G1 State honest controlled) →
      OracleComp MixedPublicReads (Option (Original schema I.PK Nonce G1 honest controlled))
    | none => pure none
    | some s => do
      let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
      some <$> originalAfterNonce I schema profile read wallet s nonce
  have remove : Prod.fst <$> prefixRecordedOriginal I schema chooseControlled pre profile read wallet =
      (recordPrefix (beforeNonce I schema chooseControlled pre) >>= fun r => next r.1) := by
    unfold prefixRecordedOriginal
    rw [map_bind]
    apply bind_congr
    rintro ⟨_ | s, reads⟩
    · rfl
    · change Prod.fst <$> ((liftComp ($ᵗ Nonce) MixedPublicReads) >>= fun nonce =>
        originalAfterNonce I schema profile read wallet s nonce >>= fun original =>
          pure (some original, reads)) = ((liftComp ($ᵗ Nonce) MixedPublicReads) >>= fun nonce =>
        some <$> originalAfterNonce I schema profile read wallet s nonce)
      simp only [map_bind, map_pure]
      apply bind_congr
      intro nonce
      rw [map_eq_bind_pure_comp]
      rfl
  rw [remove, ← bind_map_left, recordPrefix_forget]
  unfold beforeNonce originalRun
  simp only [bind_assoc]
  apply bind_congr
  intro secrets
  apply bind_congr
  intro controlledKeys
  cases reg : register (honestPublicKey ∘ secrets) controlledKeys with
  | none => simp only [pure_bind, next]
  | some registry =>
    simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro key
    apply bind_congr
    rintro ⟨state, issued⟩
    simp only [next, originalAfterNonce, map_bind]
    apply bind_congr
    intro nonce
    apply bind_congr
    rintro ⟨presentation, logs⟩
    apply bind_congr
    rintro (_ | view) <;> simp only [map_bind, map_pure, pure_bind]

end DeviceBinding.AnonymousEnrollment
