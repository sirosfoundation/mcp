-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetCoordinates
import DeviceBinding.AnonymousPrefixBudgetReadback
import DeviceBinding.AnonymousCollisionMarginal

/-! # The registered frozen original's pre-nonce SHAKE pin -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaReplay SharedShaXmd Socket AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {A B : Type} {Nonce : Type} [SampleableType Nonce]

/-- Draw the verifier nonce only after the controlled-key and issuance phase.
A pre-nonce rejection makes no nonce draw or retained check. -/
noncomputable def independentNonceSuffix (finish : A → Nonce → OracleComp MixedPublicReads B) :
    Option A → OracleComp MixedPublicReads (Option (Nonce × B))
  | none => pure none
  | some a => do
    let n ← liftComp ($ᵗ Nonce) MixedPublicReads
    (fun b => some (n,b)) <$> finish a n

theorem recordPrefixFrom_map (P : OracleComp MixedPublicReads A) (f : A → B)
    (reads : List PrefixHashRead) :
    recordPrefixFrom (f <$> P) reads = (fun z => (f z.1,z.2)) <$> recordPrefixFrom P reads := by
  simp only [recordPrefixFrom, simulateQ_map, StateT.run_map]

/-- Charge a direct prefix read to the nonce drawn after the exact cut,
regardless of how the suffix selects an accepting witness. -/
theorem recordPrefixAndRun_nonceTargets_le (setup : OracleComp MixedPublicReads (Option A))
    (finish : A → Nonce → OracleComp MixedPublicReads B) (q : Nat)
    (budget : IsQueryBoundP setup prefixHashQuery q) (fits : PrefixHashRead → Nonce → Prop)
    (unique : ∀ k n m, fits k n → fits k m → n = m)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit fits z.2.2.1 n] ≤ (q : ℝ≥0∞) * ν := by
  apply runMixedPublic_le_of_fixedPublic
  intro sha shake
  unfold recordPrefixAndRun
  rw [fixedPublic_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨_ | a, reads⟩ reachable
  · simp [independentNonceSuffix, recordPrefixFrom, fixedPublic, fixedMixedShake]
  · have size := recordPrefix_length setup q budget (fixedPublic_support sha shake _ reachable)
    have h := prefixNonceHit_le ($ᵗ Nonce) fits unique ν point reads
    simp only [independentNonceSuffix, recordPrefixFrom_bind, recordPrefixFrom_coins,
      recordPrefixFrom_map, bind_map_left, bind_assoc, fixedPublic_bind, fixedPublic_coins]
    refine (prEvent_bind_le_prEvent_of_support _ _ (PrefixNonceHit fits reads) _ ?_).trans
      (h.trans (mul_le_mul' (Nat.cast_le.mpr size) le_rfl))
    intro n _ notHit
    apply le_antisymm _ bot_le
    apply prEvent_bind_le_of_forall_le_of_support
    intro r _
    simp [fixedPublic, fixedMixedShake, notHit]

omit [SampleableType Nonce] in
/-- Properties local to the support of the open program continue to apply
when real memoized public SHA/SHAKE are run from an empty SHA table. -/
theorem runMixedPublic_le_event_of_open (P : OracleComp MixedPublicReads A) (bad charge : A → Prop)
    (covered : ∀ z ∈ support P, bad z → charge z) :
    Pr{let z ← runMixedPublic P (fun _ => none)}[bad z] ≤
      Pr{let z ← runMixedPublic P (fun _ => none)}[charge z] := by
  have exce : Pr{let z ← runMixedPublic P (fun _ => none)}[z ∉ support P] ≤ 0 := by
    apply runMixedPublic_le_of_fixedPublic
    intro sha shake
    exact (prEvent_mono_of_support _ _ (fun _ => False)
      (fun z hz bad => bad (fixedPublic_support sha shake P hz))).trans (by simp)
  calc
    _ ≤ Pr{let z ← runMixedPublic P (fun _ => none)}[charge z ∨ z ∉ support P] := by
      apply prEvent_mono
      intro z badz
      by_cases supported : z ∈ support P
      · exact Or.inl (covered z supported badz)
      · exact Or.inr supported
    _ ≤ _ := (prEvent_or_le _ _ _).trans ((add_le_add le_rfl exce).trans_eq (add_zero _))

section Rooted

variable {PK G1 : Type} {L limbs : Nat}
variable (setup : OracleComp MixedPublicReads (Option A))
variable (produce : A → Nonce → OracleComp MixedPublicReads ByteArray)
variable (profile : Profile) (issuerKey : A → PK) (read : Mode1Reader PK Nonce G1 L limbs)
variable (tail : ByteArray → Option DeviceBindingTailBytes)

/-- The issued producer first sends its wire. The registered full reader runs
on that wire under the sampled nonce, then the retained read computes its root. -/
def rootedOriginalPass (a : A) (nonce : Nonce) : OracleComp MixedPublicReads (Search.RootedObservation G1 L limbs) :=
  produce a nonce >>= fun wire => runReader (Search.rootedRead read profile (issuerKey a) nonce tail wire)

noncomputable def rootedOriginalTrace : OracleComp MixedPublicReads
    (Option A × Option (Nonce × Search.RootedObservation G1 L limbs) × List PrefixHashRead × List PrefixHashRead) :=
  recordPrefixAndRun setup (independentNonceSuffix (rootedOriginalPass produce profile issuerKey read tail))

/-- A recorded pre-nonce SHAKE cell has already fixed the selected root. -/
def RootPinned (z : Option A × Option (Nonce × Search.RootedObservation G1 L limbs) ×
    List PrefixHashRead × List PrefixHashRead) : Prop :=
  ∃ n obs root word, z.2.1 = some (n, obs, some root) ∧ PrefixHashRead.shakeRootAt z.2.2.1 root = some word

omit [SampleableType Nonce] in
private theorem runReader_budget (R : OracleComp VerifierReads A) (q : Nat)
    (bounded : IsQueryBoundP R (fun _ => True) q) : IsQueryBoundP (runReader R) prefixHashQuery q := by
  apply bounded.simulateQ_of_step
  · intro t _
    cases t <;> exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro _ h
    exact (h trivial).elim

omit [SampleableType Nonce] in
private theorem rootedRead_budget (p : Profile) (pk : PK) (n : Nonce) (wire : ByteArray) (q : Nat)
    (bounded : IsQueryBoundP (read p pk n wire) (fun _ => True) q) :
    IsQueryBoundP (runReader (Search.rootedRead read p pk n tail wire)) prefixHashQuery (q + 2) := by
  rw [rootedRead_normal]
  apply isQueryBoundP_bind (runReader_budget _ _ bounded)
  rintro (_ | view) _
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (n := 1) (m := 1) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro digest _
    cases tail wire
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem rootedOriginalSuffix_budget (qWallet qReader : Nat)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (readBound : ∀ a n wire, IsQueryBoundP (read profile (issuerKey a) n wire) (fun _ => True) qReader) :
    ∀ a, IsQueryBoundP (independentNonceSuffix (rootedOriginalPass produce profile issuerKey read tail) a)
      prefixHashQuery (qWallet + qReader + 2) := by
  rintro (_ | a)
  · exact isQueryBoundP_pure _ _ _
  · rw [independentNonceSuffix, ← Nat.zero_add (qWallet + qReader + 2)]
    apply isQueryBoundP_bind (liftCoins_budget _)
    intro n _
    rw [isQueryBoundP_map_iff, rootedOriginalPass, Nat.add_assoc]
    apply isQueryBoundP_bind (produceBound a n)
    intro wire _
    exact rootedRead_budget read tail _ _ _ _ _ (readBound a n wire)

private theorem rootPinned_charged (reps : Nat) (encode : Nonce → AnnexVerifierNonce)
    (hReader : KeepsRegisteredNonce read encode)
    {z : Option A × Option (Nonce × Search.RootedObservation G1 L limbs) × List PrefixHashRead × List PrefixHashRead}
    (seen : z ∈ support (rootedOriginalTrace setup produce profile issuerKey read tail))
    (pin : RootPinned z) :
    (∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit
      (fun r n => deviceMessageFitsNonce r (encode n)) z.2.2.1 n) ∨
    NewPrefixDigest (fun k => PrefixHashRead.shaAt k z.2.2.1)
      (fun k => PrefixHashRead.shaAt k z.2.2.2) (prefixCoordinateTargets limbs reps z.2.2.1) := by
  obtain ⟨n, ob, root, word, center, pinned⟩ := pin
  simp only [rootedOriginalTrace, recordPrefixAndRun, mem_support_bind_iff] at seen
  obtain ⟨⟨_ | a, before⟩, _, ⟨result, after⟩, pass, done⟩ := seen
  · simp [independentNonceSuffix, recordPrefixFrom] at pass
    obtain ⟨rfl, rfl⟩ := pass
    simp_all
  · simp only [support_pure, Set.mem_singleton_iff] at done
    subst z
    simp only [independentNonceSuffix, recordPrefixFrom_bind, recordPrefixFrom_coins,
      recordPrefixFrom_map, bind_map_left, mem_support_bind_iff, support_map] at pass
    obtain ⟨draw, _, ⟨observed, recorded⟩, pass, resultEq⟩ := pass
    obtain ⟨resultEq, listEq⟩ := Prod.mk.inj resultEq
    subst result
    change recorded = after at listEq
    subst recorded
    dsimp only at center pinned ⊢
    obtain ⟨nonceEq, observationEq⟩ := Prod.mk.inj (Option.some.inj center)
    subst draw
    subst observed
    rw [rootedOriginalPass, recordPrefixFrom_bind, mem_support_bind_iff] at pass
    obtain ⟨⟨wire, older⟩, _, selected⟩ := pass
    obtain ⟨acc, bytes, old, _, _, _, success, rfl⟩ :=
      rootedRead_recorded_source read profile (issuerKey a) n tail wire older after ob root selected
    obtain ⟨fits, distinct⟩ := hReader profile (issuerKey a) n wire acc.view success
    let final : Cache := fun k => PrefixHashRead.shaAt k
      (.sha (bindingAddress acc.digest bytes) root :: .sha acc.view.target.message acc.digest :: old)
    have outerRead : final (bindingAddress acc.digest bytes) = some root := by
      simp [final, PrefixHashRead.shaAt]
    have innerRead : final acc.view.target.message = some acc.digest := by
      simp [final, PrefixHashRead.shaAt, distinct]
    rcases coordinateShakePin_split limbs reps before final acc.view.target.message bytes acc.digest root
      word innerRead outerRead pinned with direct | fresh
    · obtain ⟨d, got⟩ := direct
      exact Or.inl ⟨n, (ob, some root), rfl, _, got, fits d⟩
    · exact Or.inr fresh

/-- Exact pre-nonce SHAKE pin allowance on the original producer and its
actual accepting rooted check. The two post-reader SHA calls are counted. -/
theorem rootedOriginal_pin_le (reps qPrefix qWallet qReader : Nat)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (hReader : KeepsRegisteredNonce read encode)
    (prefixBound : IsQueryBoundP setup prefixHashQuery qPrefix)
    (produceBound : ∀ a n, IsQueryBoundP (produce a n) prefixHashQuery qWallet)
    (readBound : ∀ a n wire, IsQueryBoundP (read profile (issuerKey a) n wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (rootedOriginalTrace setup produce profile issuerKey read tail) (fun _ => none)}[
      RootPinned z] ≤ (qPrefix : ℝ≥0∞) * ν + (↑(qWallet + qReader + 2) : ℝ≥0∞) *
        (((9 * qPrefix : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  refine (runMixedPublic_le_event_of_open _ _ _
    (fun z hz bad => rootPinned_charged setup produce profile issuerKey read tail reps encode hReader hz bad)).trans ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · exact recordPrefixAndRun_nonceTargets_le setup (rootedOriginalPass produce profile issuerKey read tail)
      qPrefix prefixBound (fun r n => deviceMessageFitsNonce r (encode n))
      (fun r _ _ hn hm => encodeInj (deviceMessageFitsNonce_unique r _ _ hn hm)) ν point
  · exact recordPrefixAndRun_digestTargets_le setup _ (prefixCoordinateTargets limbs reps) 9 qPrefix
      (qWallet + qReader + 2) (prefixCoordinateTargets_card limbs reps) prefixBound
      (rootedOriginalSuffix_budget produce profile issuerKey read tail qWallet qReader produceBound readBound)

end Rooted
section Enrollment

variable {honest controlled L width limbs : Nat} {G1 State : Type}
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (tail : ByteArray → Option DeviceBindingTailBytes)

/-- The selected original uses the ordinary wallet with the issued state and
honest keys, then invokes the retained full verifier with the sampled nonce. -/
noncomputable def enrollmentRootedTrace := rootedOriginalTrace
    (beforeNonce I schema chooseControlled pre)
    (fun s n => Prod.fst <$> runWallet s.secrets (wallet s.walletState n) (fun _ => []))
    profile (fun s => I.pk s.issuerKey) read tail

/-- The registration key selection and issuance costs are the actual mixed
address budgets, even when both phases depend on previous oracle replies. -/
theorem enrollmentRooted_pin_le (reps qKeys qIssue qWallet qReader : Nat)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (hReader : KeepsRegisteredNonce read encode)
    (keyBound : ∀ keys, IsQueryBoundP (chooseControlled keys) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ (s : BeforeNonce schema I.K G1 State honest controlled) n,
      IsQueryBoundP (runWallet s.secrets (wallet s.walletState n) (fun _ => [])) prefixHashQuery qWallet)
    (readBound : ∀ pk n wire, IsQueryBoundP (read profile pk n wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (enrollmentRootedTrace I schema chooseControlled pre profile read wallet tail) (fun _ => none)}[
      RootPinned z] ≤ (↑(qKeys + qIssue) : ℝ≥0∞) * ν + (↑(qWallet + qReader + 2) : ℝ≥0∞) *
        (((9 * (qKeys + qIssue) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  exact rootedOriginal_pin_le _ _ _ _ _ _ reps (qKeys + qIssue) qWallet qReader encode encodeInj hReader
    (beforeNonce_budget I schema chooseControlled pre qKeys qIssue keyBound issueBound)
    (fun s n => (isQueryBoundP_map_iff _ _ _).mpr (walletBound s n))
    (fun s n wire => readBound (I.pk s.issuerKey) n wire) ν point

/-- Take the original snapshot used by replay, and run exactly the root read
that precedes its retry. The projection preserves abort, nonce, wire, accepted
view and digest, prefix reads, and the optional root. -/
noncomputable def rootedRecordedOriginal : OracleComp MixedPublicReads
    (Option (Nonce × Search.RootedObservation G1 L limbs) × List PrefixHashRead) := do
  let (original, before) ← prefixRecordedOriginal I schema chooseControlled pre profile read wallet
  match original with
  | none => pure (none, before)
  | some original => do
    let obs : Search.Observation G1 L limbs := ⟨original.presentation, original.accepted⟩
    let root ← runReader (Search.bindingRootRead tail obs)
    pure (some (original.nonce, obs, root), before)

theorem enrollmentRootedTrace_projection :
    (fun z => (z.2.1, z.2.2.1)) <$> enrollmentRootedTrace I schema chooseControlled pre profile read wallet tail =
      rootedRecordedOriginal I schema chooseControlled pre profile read wallet tail := by
  simp only [enrollmentRootedTrace, rootedOriginalTrace, recordPrefixAndRun, rootedRecordedOriginal,
    prefixRecordedOriginal, map_bind, bind_assoc]
  apply bind_congr
  rintro ⟨_ | s, before⟩
  · simp [independentNonceSuffix, recordPrefixFrom]
  · simp only [independentNonceSuffix, recordPrefixFrom_bind, recordPrefixFrom_coins,
      recordPrefixFrom_map, bind_map_left, bind_assoc, pure_bind, map_pure, originalAfterNonce]
    apply bind_congr
    intro nonce
    have remove := recordPrefixFrom_forget_eq
      (rootedOriginalPass (fun s n => Prod.fst <$> runWallet s.secrets (wallet s.walletState n) (fun _ => []))
        profile (fun s => I.pk s.issuerKey) read tail s nonce) before
    let project := fun x : Search.RootedObservation G1 L limbs => (some (nonce,x),before)
    change (recordPrefixFrom _ before >>= pure ∘ (project ∘ Prod.fst)) = _
    rw [← map_eq_bind_pure_comp]
    rw [show (project ∘ Prod.fst) <$> recordPrefixFrom _ before = _ from
      (Functor.map_map Prod.fst project _).symm, remove]
    dsimp only [project]
    simp only [rootedOriginalPass, bind_map_left, map_bind, rootedRead_normal]
    apply bind_congr
    rintro ⟨wire, logs⟩
    apply bind_congr
    rintro (_ | view)
    · simp [Search.bindingRootRead, runReader]
    · simp only [map_bind, bind_assoc, pure_bind]
      apply bind_congr
      intro digest
      cases h : tail wire <;> simp [Search.bindingRootRead, h, runReader, simulateQ_map]

theorem rootedRecordedOriginal_pin_le (reps qKeys qIssue qWallet qReader : Nat)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (hReader : KeepsRegisteredNonce read encode)
    (keyBound : ∀ keys, IsQueryBoundP (chooseControlled keys) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ (s : BeforeNonce schema I.K G1 State honest controlled) n,
      IsQueryBoundP (runWallet s.secrets (wallet s.walletState n) (fun _ => [])) prefixHashQuery qWallet)
    (readBound : ∀ pk n wire, IsQueryBoundP (read profile pk n wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (rootedRecordedOriginal I schema chooseControlled pre profile read wallet tail) (fun _ => none)}[
      ∃ n obs root word, z.1 = some (n, obs, some root) ∧ PrefixHashRead.shakeRootAt z.2 root = some word] ≤
    (↑(qKeys + qIssue) : ℝ≥0∞) * ν + (↑(qWallet + qReader + 2) : ℝ≥0∞) *
      (((9 * (qKeys + qIssue) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let original := enrollmentRootedTrace I schema chooseControlled pre profile read wallet tail
  let rooted := rootedRecordedOriginal I schema chooseControlled pre profile read wallet tail
  have projection := enrollmentRootedTrace_projection I schema chooseControlled pre profile read wallet tail
  have law := runMixedPublic_map_law original rooted (fun _ => none) (fun z => (z.2.1, z.2.2.1)) (by
    intro sha shake
    have eq := congrArg (fixedPublic sha shake) projection
    simp only [fixedPublic, fixedMixedShake, simulateQ_map] at eq ⊢
    rw [eq])
  rw [← law.prEvent_eq, prEvent_map]
  exact enrollmentRooted_pin_le I schema chooseControlled pre profile read wallet tail reps qKeys qIssue qWallet qReader
    encode encodeInj hReader keyBound issueBound walletBound readBound ν point

end Enrollment
end DeviceBinding.AnonymousEnrollment
