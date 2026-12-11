-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredScheduleCost
import DeviceBinding.RegisteredVerifierReadsCost

/-! # SHAKE queries and genuinely new lazy cells in the registered schedule -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding Signing.ReplayAuxiliary

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Growing the lazy SHAKE memo never changes an existing word. The finite
set counts only absent cells assigned by this computation. -/
def ShakeGrowth (before after : LocalShakeCache) (q : Nat) : Prop :=
  (∀ key word, before key = some word → after key = some word) ∧
  ∃ keys : Finset ByteArray, keys.card ≤ q ∧ ∀ key, after key ≠ before key → key ∈ keys

private theorem ShakeGrowth.refl (cache : LocalShakeCache) : ShakeGrowth cache cache 0 := by
  refine ⟨fun _ _ h => h, ∅, by simp, fun _ diff => (diff rfl).elim⟩

theorem ShakeGrowth.trans {before middle after : LocalShakeCache} {q r : Nat}
    (first : ShakeGrowth before middle q) (next : ShakeGrowth middle after r) :
    ShakeGrowth before after (q+r) := by
  classical
  obtain ⟨keep₁, xs, bound₁, changed₁⟩ := first
  obtain ⟨keep₂, ys, bound₂, changed₂⟩ := next
  refine ⟨fun key word hit => keep₂ key word (keep₁ key word hit), xs ∪ ys,
    (Finset.card_union_le _ _).trans (Nat.add_le_add bound₁ bound₂), ?_⟩
  intro key changed
  by_cases same : middle key = before key
  · exact Finset.mem_union.mpr (Or.inr (changed₂ key (by rwa [same])))
  · exact Finset.mem_union.mpr (Or.inl (changed₁ key same))

private theorem localStep_shakeGrowth {honest : Nat} (q : (WalletClient honest).Domain)
    (before : LocalShakeCache) {z : (WalletClient honest).Range q × LocalShakeCache}
    (seen : z ∈ support ((localStep q).run before)) :
    ShakeGrowth before z.2 (if Search.asksShake q then 1 else 0) := by
  rcases q with base | ((key | ⟨dst,msg⟩) | key)
  · simp only [localStep, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at seen
    obtain ⟨_, _, rfl⟩ := seen
    exact ShakeGrowth.refl before
  · simp only [localStep, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at seen
    obtain ⟨_, _, rfl⟩ := seen
    exact ShakeGrowth.refl before
  · simp only [localStep, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at seen
    obtain ⟨_, _, rfl⟩ := seen
    exact ShakeGrowth.refl before
  · cases h : before key with
    | some word =>
      simp only [localStep, StateT.run, h, support_pure, Set.mem_singleton_iff] at seen
      subst z
      refine ⟨fun _ _ hit => hit, ∅, by simp [Search.asksShake], fun _ diff => (diff rfl).elim⟩
    | none =>
      simp only [localStep, StateT.run, h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at seen
      obtain ⟨word, _, rfl⟩ := seen
      refine ⟨?_, {key}, by simp [Search.asksShake], ?_⟩
      · intro k d kept
        have distinct : k ≠ key := fun eq => by rw [eq,h] at kept; cases kept
        simpa [Function.update_of_ne distinct] using kept
      · intro k changed
        by_contra notMem
        apply changed
        exact Function.update_of_ne (by simpa using notMem) _ _

/-- At most one new public SHAKE cell per logical request, including
requests made by the two registered readers. Repeated reads cost no draw. -/
theorem localRun_shakeGrowth {honest : Nat} {B : Type} (P : OracleComp (WalletClient honest) B)
    (q : Nat) (bounded : IsQueryBoundP P Search.asksShake q) (initial : LocalShakeCache)
    {z : B × LocalShakeCache} (seen : z ∈ support (localRun P initial)) : ShakeGrowth initial z.2 q := by
  induction P using OracleComp.inductionOn generalizing q initial with
  | pure _ =>
    simp only [localRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    rw [seen]
    exact ⟨fun _ _ hit => hit, ∅, by simp, fun _ diff => (diff rfl).elim⟩
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [localRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at seen
    obtain ⟨⟨answer, cache⟩, reached, rest⟩ := seen
    have total : (if Search.asksShake t then 1 else 0) + (if Search.asksShake t then q-1 else q) = q := by
      by_cases counts : Search.asksShake t
      · have positive := bounded.1.resolve_left (fun hn => hn counts)
        simp [counts]
        omega
      · simp [counts]
    rw [← total]
    exact (localStep_shakeGrowth _ _ reached).trans (ih answer _ (bounded.2 answer) cache rest)

private theorem verifierShake_budget {honest : Nat} {B : Type} (P : OracleComp VerifierReads B) (q : Nat)
    (bounded : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (simulateQ (Search.verifierPort (honest := honest)) P) Search.asksShake q := by
  apply bounded.simulateQ_of_step
  · rintro (_ | k) h
    · cases h
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · rintro (k | _) h
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [Search.asksShake])
    · exact (h rfl).elim

private theorem observationRead_shakeBudget {PK Nonce G1 : Type} {L limbs : Nat}
    (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile) (pk : PK) (n : Nonce) (wire : ByteArray) (q : Nat)
    (bounded : IsQueryBoundP (read p pk n wire) (fun u => u.isRight = true) q) :
    IsQueryBoundP (Search.observationRead read p pk n wire) (fun u => u.isRight = true) q := by
  unfold Search.observationRead
  apply isQueryBoundP_bind (m := 0) bounded
  rintro (_ | view) _
  · exact isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

variable {honest limbs N L : Nat} (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

private theorem parsedReadback_shakeBudget (p : Profile) (pk : I.PK) (nonce wire : ByteArray) (r : Nat)
    (bounded : IsQueryBoundP (full p pk nonce wire) (fun u => u.isRight = true) r) :
    IsQueryBoundP (parsedReadback base req full I v parsed p pk nonce wire) (fun u => u.isRight = true) (r+1) := by
  apply isQueryBoundP_bind bounded
  rintro (_ | env) _
  · exact isQueryBoundP_pure _ _ _
  · dsimp only
    split
    · exact isQueryBoundP_pure _ _ _
    · suffices ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
          (fun u => u.isRight = true) 1 from this _
      intro out
      have cap := registeredVerifierReads_cost false true base.pedersen v (profile := p) parsed out
      have exactCap : IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
          (verifierCost false true) 1 := by simpa using cap
      apply IsQueryBoundP.of_imp _ exactCap
      intro t counted
      cases t <;> simp_all [verifierCost]

/-- Per-row logical SHAKE requests. The first accepted-message digest and
BBS center seed read cost SHA only. The native observer reads one SHAKE word. -/
theorem registeredRow_shakeBudget (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (h r : Nat)
    (walletBound : IsQueryBoundP wallet Search.asksShake h)
    (sourceBound : ∀ wire, IsQueryBoundP (full p pk nonce wire) (fun u => u.isRight = true) r) :
    IsQueryBoundP (registeredRow base I v parsed req full p pk nonce wallet) Search.asksShake (h+2*r+1) := by
  let reader := encodedRegisteredReader base I (fun n : ByteArray => n) req full
  have rb (wire : ByteArray) : IsQueryBoundP (reader p pk nonce wire) (fun u => u.isRight = true) r := by
    change IsQueryBoundP (registeredMode1Reader base req full p pk nonce wire) (fun u => u.isRight = true) r
    rw [registeredMode1Reader, isQueryBoundP_map_iff]
    exact sourceBound wire
  unfold registeredRow
  rw [show h+2*r+1 = h+(r+((r+1)+0)) by omega]
  apply isQueryBoundP_bind walletBound
  intro wire _
  apply isQueryBoundP_bind (verifierShake_budget _ _ (observationRead_shakeBudget reader p pk nonce wire r (rb wire)))
  intro original _
  apply isQueryBoundP_bind (verifierShake_budget _ _ (parsedReadback_shakeBudget base I v parsed req full p pk nonce wire r
    (sourceBound wire)))
  rintro (_ | obs) _
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ 0)
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [Search.asksShake]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem ReplayPass.wallet_shakeBudget {A : Type} (pass : ReplayPass limbs)
    (P : OracleComp (WalletClient honest) A) (k : Nat) (bounded : IsQueryBoundP P Search.asksShake k) :
    IsQueryBoundP (pass.wallet P) Search.asksShake k := by
  cases pass with
  | original | bbsSeed | auxiliary => exact bounded
  | shake address word =>
    apply bounded.simulateQ_of_step
    · rintro (_ | (_ | t)) h
      · exact False.elim h
      · exact False.elim h
      · simp only [Search.shakeStep]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · rintro (_ | (_ | t)) h
      · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [Search.asksShake])
      · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [Search.asksShake])
      · exact (h trivial).elim

private theorem walletTape_shakeBudget {A : Type} (P : OracleComp (WalletClient honest) A)
    (tape : fixedTape.World) (q : Nat) (bounded : IsQueryBoundP P Search.asksShake q) :
    IsQueryBoundP (walletTape P tape) Search.asksShake q := by
  have same : (Search.asksShake : (WalletClient honest).Domain → Prop) =
      fun t => auxCost Sum.isRight t = true := by
    funext t
    rcases t with _ | (_ | _) <;> simp [Search.asksShake,auxCost]
  have ordinary : IsQueryBoundP P (fun t => auxCost Sum.isRight t = true) q := by
    apply IsQueryBoundP.of_imp _ bounded
    intro t counted
    rwa [same]
  have taped : IsQueryBoundP (walletTape P tape) (fun t => auxCost Sum.isRight t = true) q := by
    rw [walletTape, isQueryBoundP_map_iff]
    exact relay_auxBudget _ _ _ _ _ ordinary
  apply IsQueryBoundP.of_imp _ taped
  intro t counted
  exact (congrFun same t).mp counted

private theorem addressRun_reachable {A : Type} (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (s : Signing.PassLog P256Scalar (SignRequest honest))
    {z : A × Signing.PassLog P256Scalar (SignRequest honest)}
    (seen : z ∈ support (addressRun route P s)) : z.1 ∈ support P := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure _ =>
    simp only [addressRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    rw [seen]
    simp
  | query_bind q cont ih =>
    simp only [addressRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at seen
    obtain ⟨⟨answer, log'⟩, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer log' reached⟩

private theorem walletPass_shakeGrowth {A : Type} (route : ByteArray → ByteArray)
    (P : OracleComp (WalletClient honest) A) (tape : fixedTape.World) (initial : LocalShakeCache)
    (q : Nat) (bounded : IsQueryBoundP P Search.asksShake q)
    {z : (A × WalletLog honest) × fixedTape.World × LocalShakeCache}
    (seen : z ∈ support (walletPass route P tape initial)) : ShakeGrowth initial z.2.2 q := by
  rw [walletPass, support_map] at seen
  obtain ⟨out, reached, rfl⟩ := seen
  exact localRun_shakeGrowth _ q (walletTape_shakeBudget P tape q bounded) _ (addressRun_reachable _ _ _ reached)

theorem allPasses_shakeGrowth {A : Type} (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (pick : Nat → List (A × WalletLog honest) → ReplayPass limbs) (q : Nat)
    (bounded : IsQueryBoundP P Search.asksShake q) (T j : Nat) (old : List (A × WalletLog honest))
    (tape : fixedTape.World) (initial : LocalShakeCache)
    {z : List (A × WalletLog honest) × fixedTape.World × LocalShakeCache}
    (seen : z ∈ support (allPasses reps P pick T j old tape initial)) : ShakeGrowth initial z.2.2 (T*q) := by
  induction T generalizing j old tape initial with
  | zero =>
    simp only [allPasses, support_pure, Set.mem_singleton_iff] at seen
    rw [seen, Nat.zero_mul]
    exact ShakeGrowth.refl _
  | succ k ih =>
    simp only [allPasses, mem_support_bind_iff] at seen
    obtain ⟨route, _, ⟨row,newTape,newShake⟩, ran, rest⟩ := seen
    rw [Nat.succ_mul, Nat.add_comm (k*q) q]
    exact (walletPass_shakeGrowth route _ tape initial q ((pick j old).wallet_shakeBudget P q bounded) ran).trans
      (ih _ _ newTape newShake rest)

/-- Fresh local SHAKE draws in the physical registered schedule, including
both source checks and the native bit projection. The client exposes no
SHAKE port to the ordinary byte-message challenge. -/
theorem registeredRows_shakeGrowth (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (signCache : Cache honest) (h r : Nat)
    (walletBound : IsQueryBoundP wallet Search.asksShake h)
    (sourceBound : ∀ wire, IsQueryBoundP (full p pk nonce wire) (fun u => u.isRight = true) r)
    {z : (List (LayoutRow base × WalletLog honest) × fixedTape.World × LocalShakeCache) × Cache honest}
    (seen : z ∈ support (compiled (registeredRows base I v parsed req full p pk nonce wallet S T U V words initial) signCache)) :
    ShakeGrowth initial z.1.2.2 (passCount p limbs S T U V*(h+2*r+1)) := by
  exact allPasses_shakeGrowth _ _ _ _ (registeredRow_shakeBudget base I v parsed req full p pk nonce wallet h r walletBound
    sourceBound) _ _ _ _ _ (compiled_reachable _ _ seen)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
