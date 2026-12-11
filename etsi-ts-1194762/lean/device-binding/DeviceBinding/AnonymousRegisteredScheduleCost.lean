-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredReplayRows
import DeviceBinding.AnonymousProducerTotalCost
import DeviceBinding.AnonymousProducerRawCost
import DeviceBinding.AnonymousSearchConditioned

/-! # Exact pass count and ordinary signer allowance of the native registered schedule -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding Signing.ReplayAuxiliary

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest limbs : Nat} {A : Type}

/-- Even a refused or repeated wallet output completes one whole scheduled
pass. The output history records its place once. -/
theorem allPasses_length (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (choose : Nat → List (A × WalletLog honest) → ReplayPass limbs)
    (T j : Nat) (previous : List (A × WalletLog honest)) (tape : fixedTape.World) (shake : LocalShakeCache)
    {z : List (A × WalletLog honest) × fixedTape.World × LocalShakeCache}
    (seen : z ∈ support (allPasses reps P choose T j previous tape shake)) :
    z.1.length = T + previous.length := by
  induction T generalizing j previous tape shake with
  | zero =>
    simp only [allPasses, support_pure, Set.mem_singleton_iff] at seen
    rw [seen, Nat.zero_add]
  | succ k ih =>
    simp only [allPasses, mem_support_bind_iff] at seen
    obtain ⟨_, _, ⟨row, nextTape, nextShake⟩, _, reached⟩ := seen
    rw [ih (j+1) (row::previous) nextTape nextShake reached]
    simp only [List.length_cons]
    omega

theorem compiled_reachable (P : OracleComp (Requests honest) A) (cache : Cache honest)
    {z : A × Cache honest} (seen : z ∈ support (compiled P cache)) : z.1 ∈ support P := by
  induction P using OracleComp.inductionOn generalizing cache with
  | pure _ =>
    simp only [compiled, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    rw [seen]
    simp
  | query_bind q cont ih =>
    simp only [compiled, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at seen
    obtain ⟨⟨answer, cache'⟩, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer cache' reached⟩

private theorem ReplayPass.address_noSigning (pass : ReplayPass limbs) (reps : Nat) :
    IsQueryBoundP (pass.address (honest := honest) reps) (fun u => signCost u = true) 0 := by
  cases pass with
  | original | shake | bbsSeed => exact isQueryBoundP_pure _ _ 0
  | auxiliary root payload job => exact jobRoute_noSigning _ root payload job

private theorem ReplayPass.wallet_signBudget (pass : ReplayPass limbs) (P : OracleComp (WalletClient honest) A)
    (s : Nat) (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (pass.wallet P) (fun q => baseCost Sum.isRight q = true) s := by
  cases pass with
  | original | bbsSeed | auxiliary => exact budget
  | shake address word => exact Search.modified_signBudget P s address word budget

theorem allPasses_signBudget (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (choose : Nat → List (A × WalletLog honest) → ReplayPass limbs)
    (s : Nat) (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s)
    (T j : Nat) (previous : List (A × WalletLog honest)) (tape : fixedTape.World) (shake : LocalShakeCache) :
    IsQueryBoundP (allPasses reps P choose T j previous tape shake) (fun q => signCost q = true) (T*s) := by
  induction T generalizing j previous tape shake with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ k ih =>
    rw [allPasses, Nat.succ_mul, Nat.add_comm (k*s) s, ← Nat.zero_add (s + k*s)]
    apply isQueryBoundP_bind ((choose j previous).address_noSigning reps)
    intro route _
    exact isQueryBoundP_bind (walletPass_signBudget _ _ tape shake s ((choose j previous).wallet_signBudget _ s budget))
      (fun z _ => ih _ _ _ _)

private theorem verifier_noSigning {B : Type} (P : OracleComp VerifierReads B) :
    IsQueryBoundP (simulateQ (Search.verifierPort (honest := honest)) P) (fun q => baseCost Sum.isRight q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    cases q <;> exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost]))
      (fun a _ => ih a)

variable {N L : Nat} (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

theorem registeredRow_signBudget (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (s : Nat)
    (budget : IsQueryBoundP wallet (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (registeredRow base I v parsed req full p pk nonce wallet)
      (fun q => baseCost Sum.isRight q = true) s := by
  unfold registeredRow
  apply isQueryBoundP_bind (m := 0) budget
  intro wire _
  apply isQueryBoundP_bind (n := 0) (m := 0) (verifier_noSigning _)
  intro original _
  apply isQueryBoundP_bind (n := 0) (m := 0) (verifier_noSigning _)
  rintro (_ | obs) _
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ 0)
    unfold readCenter
    apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ 0)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost])

/-- Exact number of completed physical wallet passes, even with no center.
The compiled ordinary-signing client returns every row it ran. -/
theorem registeredRows_completed (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (signCache : Cache honest)
    {z : (List (LayoutRow base × WalletLog honest) × fixedTape.World × LocalShakeCache) × Cache honest}
    (seen : z ∈ support (compiled (registeredRows base I v parsed req full p pk nonce wallet S T U V words initial) signCache)) :
    z.1.1.length = passCount p limbs S T U V := by
  have reached := compiled_reachable _ _ seen
  unfold registeredRows at reached
  simpa only [List.length_nil, Nat.add_zero] using allPasses_length _ _ _ _ _ _ _ _ reached

/-- Only wallet-originated signing queries reach the ordinary signer.
Both registered reader legs and every phase selector are public. -/
theorem registeredRows_signBudget (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (signCache : Cache honest) (s : Nat)
    (budget : IsQueryBoundP wallet (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (compiled (registeredRows base I v parsed req full p pk nonce wallet S T U V words initial) signCache)
      (fun q => nativeSignCost q = true) (passCount p limbs S T U V * s) := by
  apply compiled_signBudget
  exact allPasses_signBudget _ _ _ s
    (registeredRow_signBudget base I v parsed req full p pk nonce wallet s budget) _ _ _ _ _

theorem queryBound_or {ι B : Type} {S : OracleSpec ι} (P : OracleComp S B)
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q] (n m : Nat)
    (hp : IsQueryBoundP P p n) (hq : IsQueryBoundP P q m) :
    IsQueryBoundP P (fun t => p t ∨ q t) (n+m) := by
  induction P using OracleComp.inductionOn generalizing n m with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hp hq ⊢
    have hpos : p t → 0 < n := fun h => hp.1.resolve_left (fun hn => hn h)
    have qpos : q t → 0 < m := fun h => hq.1.resolve_left (fun hn => hn h)
    constructor
    · by_cases a : p t <;> by_cases b : q t <;> simp [a,b] at hpos qpos ⊢ <;> omega
    · intro u
      apply (ih u _ _ (hp.2 u) (hq.2 u)).mono
      by_cases a : p t <;> by_cases b : q t <;> simp [a,b] at hpos qpos ⊢ <;> omega

private theorem addressRun_shaBudget (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) (cap : Nat)
    (budget : IsQueryBoundP P (fun t => t.isRight = true ∨ nativeSignCost t = true) cap) :
    IsQueryBoundP (addressRun route P st) (fun u => shaCost u = true) cap := by
  refine budget.simulateQ_run_StateT_of_step (fun t state => ?_) _
  rcases t with (n | ⟨who,msg⟩) | msg
  · simp only [addressStep, StateT.run_lift, Sum.isRight, nativeSignCost, baseCost, Bool.false_eq_true,
      or_self, ↓reduceIte]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [shaCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [addressStep, StateT.run, isQueryBoundP_map_iff, Sum.isRight, nativeSignCost, baseCost,
      Bool.false_eq_true, or_true, ↓reduceIte]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · simp only [addressStep, StateT.run_lift, Sum.isRight, nativeSignCost, baseCost,
      true_or, ↓reduceIte]
    exact isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- A forwarded native signing query pays for its public digest lookup,
even on a memo hit. XMD is expanded into three ordinary SHA calls. -/
theorem walletPass_shaBudget (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A)
    (tape : fixedTape.World) (initial : LocalShakeCache) (h s : Nat)
    (publicBound : IsQueryBoundP P (fun q => publicCost q = true) h)
    (signBound : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (walletPass route P tape initial) (fun u => shaCost u = true) (3*h+s) := by
  rw [walletPass, isQueryBoundP_map_iff]
  apply addressRun_shaBudget
  apply queryBound_or
  · apply localRun_shaBudget
    rw [walletTape, isQueryBoundP_map_iff]
    exact relay_auxBudget _ _ _ _ _ publicBound
  · apply localRun_signBudget
    rw [walletTape, isQueryBoundP_map_iff]
    exact relay_baseBudget Signing.fixedTapePassImpl Sum.isRight Sum.isRight Signing.fixedTapeStep_budget P _ s signBound

private theorem ReplayPass.wallet_publicBudget (pass : ReplayPass limbs) (P : OracleComp (WalletClient honest) A)
    (h : Nat) (budget : IsQueryBoundP P (fun q => publicCost q = true) h) :
    IsQueryBoundP (pass.wallet P) (fun q => publicCost q = true) h := by
  cases pass with
  | original | bbsSeed | auxiliary => exact budget
  | shake address word => exact patchedPublicBudget P address word h budget

/-- SHA address lookups used only for publicly choosing the next route. The
BBS seed pass already retained its seed on the original row. -/
def ReplayPass.routeReads : ReplayPass limbs → Nat
  | .auxiliary _ _ (.field ..) | .auxiliary _ _ (.bbs ..) => 1
  | _ => 0

theorem ReplayPass.address_shaBudget (pass : ReplayPass limbs) (reps : Nat) :
    IsQueryBoundP (pass.address (honest := honest) reps) (fun u => shaCost u = true) pass.routeReads := by
  cases pass with
  | original | shake | bbsSeed => exact isQueryBoundP_pure _ _ 0
  | auxiliary root payload job =>
    cases job with
    | transfer => exact isQueryBoundP_pure _ _ 0
    | field | bbs =>
      exact isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        (fun _ _ => isQueryBoundP_pure _ _ 0)

def scheduledRouteSum (cost : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,j => cost j + scheduledRouteSum cost k (j+1)

theorem allPasses_shaBudget (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (choose : Nat → List (A × WalletLog honest) → ReplayPass limbs) (routeCap : Nat → Nat)
    (routes : ∀ j earlier, (choose j earlier).routeReads ≤ routeCap j)
    (h s : Nat) (publicBound : IsQueryBoundP P (fun q => publicCost q = true) h)
    (signBound : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s)
    (T j : Nat) (previous : List (A × WalletLog honest)) (tape : fixedTape.World) (initial : LocalShakeCache) :
    IsQueryBoundP (allPasses reps P choose T j previous tape initial) (fun q => shaCost q = true)
      (T*(3*h+s) + scheduledRouteSum routeCap T j) := by
  induction T generalizing j previous tape initial with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ k ih =>
    rw [allPasses, scheduledRouteSum, Nat.succ_mul]
    rw [show (k * (3*h+s) + (3*h+s)) + (routeCap j + scheduledRouteSum routeCap k (j+1)) =
      routeCap j + ((3*h+s) + (k*(3*h+s) + scheduledRouteSum routeCap k (j+1))) by omega]
    apply isQueryBoundP_bind (((choose j previous).address_shaBudget reps).mono (routes j previous))
    intro route _
    apply isQueryBoundP_bind (walletPass_shaBudget route _ tape initial h s
      ((choose j previous).wallet_publicBudget P h publicBound) ((choose j previous).wallet_signBudget P s signBound))
    intro out _
    exact ih _ _ _ _

private def phaseRouteReads {S T U V : Nat} : PhaseIndex limbs S T U V → Nat
  | .inr (.inr (.inr (.inl _))) => 1
  | _ => 0

private theorem phase_routeReads {S T U V : Nat} (words : Fin S → Prefix128) (pass : PhaseIndex limbs S T U V) :
    (phase words pass).routeReads = phaseRouteReads pass := by
  rcases pass with _ | _ | _ | _ | _ <;> rfl

def fieldRoleCount : Profile → Nat
  | .sharedBit => 1
  | .separatePA => 129

private theorem choices_routeReads (p : Profile) (limbs S T U V : Nat) (center : Center) :
    (choices (limbs := limbs) p S T U V center).map phaseRouteReads =
      List.replicate S 0 ++ (List.finRange limbs).flatMap (fun _ => List.replicate T 0) ++
        (fieldRounds p).flatMap (fun _ => List.replicate U 1) ++ List.replicate V 0 := by
  simp [choices, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, phaseRouteReads]

private def fixedRouteCounts (p : Profile) (limbs S T U V : Nat) : List Nat :=
  0 :: (choices (limbs := limbs) p S T U V ⟨0,0⟩).map phaseRouteReads

private theorem selectOriginal_routeReads {B : Type} (center : B → Option Center)
    (p : Profile) (S T U V : Nat) (words : Fin S → Prefix128) (j : Nat) (earlier : List B) :
    (phase words (selectOriginal (limbs := limbs) center p S T U V j earlier)).routeReads ≤
      ((fixedRouteCounts p limbs S T U V)[j]?).getD 0 := by
  rw [phase_routeReads]
  cases j with
  | zero => rfl
  | succ j =>
    simp only [selectOriginal, fixedRouteCounts, List.getElem?_cons_succ]
    cases h : earlier.getLast?.bind center with
    | none =>
      change phaseRouteReads ((earlier.getLast?.bind center |>.bind fun c =>
        (choices (limbs := limbs) p S T U V c)[j]?).getD (.inl ())) ≤ _
      rw [h]
      exact Nat.zero_le _
    | some c =>
      change phaseRouteReads ((earlier.getLast?.bind center |>.bind fun c =>
        (choices (limbs := limbs) p S T U V c)[j]?).getD (.inl ())) ≤ _
      rw [h, Option.bind_some]
      rw [choices_routeReads p limbs S T U V, ← choices_routeReads p limbs S T U V c, List.getElem?_map]
      cases (choices (limbs := limbs) p S T U V c)[j]? <;> rfl

private theorem scheduledRouteSum_shift (cost : Nat → Nat) (k j : Nat) :
    scheduledRouteSum cost k (j+1) = scheduledRouteSum (fun i => cost (i+1)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ n ih => simp only [scheduledRouteSum, ih (j+1)]

private theorem scheduledRouteSum_getElem (counts : List Nat) :
    scheduledRouteSum (fun i => (counts[i]?).getD 0) counts.length 0 = counts.sum := by
  induction counts with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.length_cons, scheduledRouteSum, List.getElem?_cons_zero, Option.getD_some, List.sum_cons]
    rw [scheduledRouteSum_shift]
    exact congrArg (n + ·) ih

private theorem fixedRouteCounts_length (p : Profile) (limbs S T U V : Nat) :
    (fixedRouteCounts p limbs S T U V).length = passCount p limbs S T U V := by
  cases p <;> simp only [fixedRouteCounts, List.length_cons, List.length_map, choices_length, passCount] <;> omega

private theorem flatReplicate_sum {B : Type} (xs : List B) (count value : Nat) :
    (xs.flatMap fun _ => List.replicate count value).sum = xs.length * (count * value) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Selection can require one public SHA lookup per field trial. The
registered BBS, transfer, SHAKE and initial passes make no route lookup. -/
theorem registeredRouteCount (p : Profile) (limbs S T U V : Nat) :
    scheduledRouteSum (fun i => ((fixedRouteCounts p limbs S T U V)[i]?).getD 0)
      (passCount p limbs S T U V) 0 = fieldRoleCount p * U := by
  rw [← fixedRouteCounts_length, scheduledRouteSum_getElem]
  simp only [fixedRouteCounts, choices_routeReads, List.sum_cons, List.sum_append, List.sum_replicate_nat,
    flatReplicate_sum, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  cases p <;> simp [fieldRounds, fieldRoleCount]

private theorem readCenter_onePublic (root : BindingDigest) (payload : ByteArray) :
    IsQueryBoundP (readCenter (honest := honest) root payload) (fun u => publicCost u = true) 1 :=
  isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Each row uses one wallet, two full source calls, the first reader's
accepted-message digest, the native readback and the saved BBS seed lookup. -/
theorem registeredRow_publicBudget (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (h r rNative : Nat)
    (walletBound : IsQueryBoundP wallet (fun q => publicCost q = true) h)
    (sourceBound : ∀ wire, IsQueryBoundP (full p pk nonce wire) (fun _ => True) r)
    (nativeBound : ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (registeredRow base I v parsed req full p pk nonce wallet)
      (fun q => publicCost q = true) (h+2*r+rNative+2) := by
  let reader := encodedRegisteredReader base I (fun n : ByteArray => n) req full
  have rb (wire : ByteArray) : IsQueryBoundP (reader p pk nonce wire) (fun _ => True) r := by
    change IsQueryBoundP (registeredMode1Reader base req full p pk nonce wire) (fun _ => True) r
    rw [registeredMode1Reader, isQueryBoundP_map_iff]
    exact sourceBound wire
  unfold registeredRow
  rw [show h+2*r+rNative+2 = h+((r+1)+((r+rNative)+1)) by omega]
  apply isQueryBoundP_bind walletBound
  intro wire _
  apply isQueryBoundP_bind (verifierPublicBudget _ _ (observationReadBudget reader p pk nonce wire r (rb wire)))
  intro original _
  apply isQueryBoundP_bind (verifierPublicBudget _ _ (parsedReadback_budget base I v parsed req full p pk nonce wire r rNative
    (sourceBound wire) nativeBound))
  rintro (_ | obs) _
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind (m := 0) (readCenter_onePublic _ _) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The native client's public SHA port includes routed logical signing
digests. The extra per-field route lookup is charged once per scheduled trial. -/
theorem registeredRows_shaBudget (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (signCache : Cache honest) (h s r rNative : Nat)
    (walletBound : IsQueryBoundP wallet (fun q => publicCost q = true) h)
    (signBound : IsQueryBoundP wallet (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ wire, IsQueryBoundP (full p pk nonce wire) (fun _ => True) r)
    (nativeBound : ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (compiled (registeredRows base I v parsed req full p pk nonce wallet S T U V words initial) signCache)
      (fun q => q.isRight = true) (passCount p limbs S T U V*(3*(h+2*r+rNative+2)+s)+fieldRoleCount p*U) := by
  apply compiled_rawBudget
  rw [← registeredRouteCount p limbs S T U V]
  exact allPasses_shaBudget _ _ _ _
    (selectOriginal_routeReads (rowCenter base (honest := honest)) p S T U V words)
    (h+2*r+rNative+2) s (registeredRow_publicBudget base I v parsed req full p pk nonce wallet h r rNative
      walletBound sourceBound nativeBound) (registeredRow_signBudget base I v parsed req full p pk nonce wallet s signBound)
    _ _ _ _ _

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
