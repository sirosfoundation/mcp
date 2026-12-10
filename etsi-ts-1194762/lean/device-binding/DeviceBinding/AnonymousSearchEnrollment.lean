-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchLazy
import DeviceBinding.AnonymousSearchCenter

/-! The anonymous enrollment search with the actual pre-nonce registration,
nonce, wallet, verifier and target digest/root reads. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {honest controlled L width limbs : Nat} {A State Nonce G1 PK : Type}

private theorem port_budget (P : OracleComp VerifierReads A) (q : Nat)
    (budget : IsQueryBoundP P (fun t => Sum.isRight t = true) q) :
    IsQueryBoundP (simulateQ (verifierPort (honest := honest)) P) asksShake q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind, simulateQ_spec_query]
    cases t with
    | inl k =>
      apply (isQueryBoundP_query_bind_iff _ _ _ _).mpr
      exact ⟨Or.inl (by simp [asksShake]), fun r => ih r _ (budget.2 r)⟩
    | inr k =>
      apply (isQueryBoundP_query_bind_iff _ _ _ _).mpr
      exact ⟨Or.inr (budget.1.resolve_left (by simp)), fun r => ih r _ (budget.2 r)⟩

private theorem rootedRead_budget (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile)
    (pk : PK) (n : Nonce) (tail : ByteArray → Option DeviceBindingTailBytes) (wire : ByteArray) (q : Nat)
    (budget : IsQueryBoundP (read p pk n wire) (fun t => Sum.isRight t = true) q) :
    IsQueryBoundP (rootedRead read p pk n tail wire) (fun t => Sum.isRight t = true) q := by
  unfold rootedRead observationRead
  rw [bind_assoc]
  apply isQueryBoundP_bind (m := 0) budget
  rintro (_|view) _
  · simp [bindingRootRead]
  · simp only [bind_assoc, pure_bind]
    rw [← Nat.zero_add 0]
    apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
    intro digest _
    unfold bindingRootRead
    split
    · simp [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    · simp

theorem rootedWallet_shakeBudget (P : OracleComp (WalletClient honest) ByteArray)
    (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile) (pk : PK) (n : Nonce)
    (tail : ByteArray → Option DeviceBindingTailBytes) (qWallet qReader : Nat)
    (walletBound : IsQueryBoundP P asksShake qWallet)
    (readerBound : ∀ wire, IsQueryBoundP (read p pk n wire) (fun t => Sum.isRight t = true) qReader) :
    IsQueryBoundP (rootedWallet (observedWallet P read p pk n) tail) asksShake (qWallet + qReader) := by
  have prog : rootedWallet (observedWallet P read p pk n) tail =
      P >>= fun wire => simulateQ verifierPort (rootedRead read p pk n tail wire) := by
    simp only [rootedWallet, observedWallet, rootedRead, bind_assoc, simulateQ_bind, simulateQ_map]
  rw [prog]
  exact isQueryBoundP_bind walletBound fun wire _ =>
    port_budget _ _ (rootedRead_budget read p pk n tail wire qReader (readerBound wire))

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (tail : ByteArray → Option DeviceBindingTailBytes)

private noncomputable def afterNonce (state : Option (BeforeNonce schema I.K G1 State honest controlled)) :
    ProbComp (Option (BeforeNonce schema I.K G1 State honest controlled × Nonce)) :=
  match state with
  | none => pure none
  | some s => (fun n => some (s,n)) <$> ($ᵗ Nonce)

/-- The scored failure starts at the frozen pre-nonce program. The exact
canonical reads of registration and issuance form the mask. Only an original
with an accepted byte reader and parsed binding root can contribute. -/
noncomputable def enrollmentSearch (T : Nat) : OracleComp MixedPublicReads Bool :=
  recordedSearch (beforeNonce I schema chooseControlled pre) (afterNonce I schema)
    (fun s => s.1.secrets)
    (fun s => rootedWallet (observedWallet (wallet s.1.walletState s.2) read profile (I.pk s.1.issuerKey) s.2) tail)
    (fun _ z => z.1.accepted.isSome && z.2.isSome) (fun _ z => z.2.getD 0) T (fun _ _ => [])

/-- SHAKE search loss over the whole anonymous registration and replay
experiment. The wallet and verifier budgets count actual raw SHAKE reads.
The accepted-message digest and parsed binding root use SHA-256. -/
theorem enrollmentSearch_miss (qWallet qReader h T : Nat)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) asksShake qWallet)
    (readerBound : ∀ pk n wire, IsQueryBoundP (read profile pk n wire) (fun t => Sum.isRight t = true) qReader)
    (initial : Cache) :
    Pr{let z ← runMixedPublic (enrollmentSearch I schema chooseControlled pre profile read wallet tail T) initial}[z = true] ≤
      (((qWallet+qReader+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h T := by
  apply recordedSearch_miss
  rintro ⟨s,n⟩
  exact rootedWallet_shakeBudget _ _ _ _ _ _ _ _ (walletBound _ _) (readerBound _ _)

end DeviceBinding.AnonymousEnrollment.Search
