-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkRegisteredPass

/-! # SHA accounting for the registered one-replay algorithm

The budget starts at the caller's public interface. SHA inside each physical
signature costs one, XMD costs three primitive queries and SHAKE costs none.
Verification overhead is the existing profile-specific registered count.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

private theorem queryCharge {ι : Type} {S : OracleSpec ι} (cost : ι → Nat) (t : ι) :
    PFunctor.FreeM.IsChargeBound (S.query t : OracleComp S _) cost (cost t) := by
  rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
  change 0 + cost t ≤ cost t
  simp

private theorem mapCharge {ι A B : Type} {S : OracleSpec ι} {cost : ι → Nat} {n : Nat}
    {P : OracleComp S A} (h : PFunctor.FreeM.IsChargeBound P cost n) (f : A → B) :
    PFunctor.FreeM.IsChargeBound (f <$> P) cost n := by
  rw [map_eq_bind_pure_comp]
  exact h.bind (B₂ := 0) fun x => PFunctor.FreeM.isChargeBound_pure (f x)

private def auxCharge : ReplayAux.Domain → Nat
  | .inl (.inl _) => 1
  | .inl (.inr _) => 3
  | .inr _ => 0

private def signedCharge {K : Type} : (Nat ⊕ K) ⊕ ReplayAux.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr t => auxCharge t

private theorem relayCharge {K J A State : Type}
    {Base : OracleSpec (Nat ⊕ K)} {Next : OracleSpec (Nat ⊕ J)}
    (handler : QueryImpl Base (StateT State (OracleComp Next)))
    (stepBound : ∀ t st, IsQueryBoundP ((handler t).run st) (fun u => u.isRight = true)
      (if t.isRight = true then 1 else 0))
    (P : OracleComp (Base + ReplayAux) A) (st : State) (q : Nat)
    (bound : PFunctor.FreeM.IsChargeBound P signedCharge q) :
    PFunctor.FreeM.IsChargeBound ((simulateQ (Signing.ReplayAuxiliary.relay handler) P).run st) signedCharge q := by
  apply bound.run_liftM
  intro t start
  rcases t with t | aux
  · have base := (isQueryBoundP_iff_isChargeBound _ _ _).mp (stepBound t start)
    let embed : QueryImpl Next (OracleComp (Next + ReplayAux)) :=
      fun u => (Next + ReplayAux).query (.inl u)
    have steps (u : Next.Domain) : PFunctor.FreeM.IsChargeBound (embed u) signedCharge
        (if u.isRight = true then 1 else 0) := by
      cases u <;> exact queryCharge _ _
    cases t <;> exact base.liftM embed steps
  · rw [Signing.ReplayAuxiliary.relay_aux]
    exact mapCharge (queryCharge _ _) _

/-- Memoizing a replay pass preserves its weighted public SHA query budget. -/
theorem tapePass_shaCharge {A : Type} (P : OracleComp Client A) (memo : ReplayMemo) (q : Nat)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    PFunctor.FreeM.IsChargeBound (tapePass P memo) clientShaCharge q := by
  have eq : clientShaCharge = signedCharge := by
    funext t
    rcases t with (n | m) | ((k | x) | k) <;> rfl
  rw [eq] at budget ⊢
  unfold tapePass Signing.ReplayAuxiliary.forwardTapePass
  apply mapCharge
  apply relayCharge _ Signing.forwardSigningStep_budget
  apply mapCharge
  apply relayCharge _ Signing.fixedTapeStep_budget
  apply mapCharge
  exact relayCharge _ addressPhysical_signStep _ _ q budget

private theorem replaceCharge {A : Type} (target : ByteArray) (word : Prefix128)
    (P : OracleComp Client A) (q : Nat) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    PFunctor.FreeM.IsChargeBound (replace target word P) clientShaCharge q := by
  apply budget.liftM
  intro t
  rcases t with p | (x | k)
  · exact queryCharge _ _
  · exact queryCharge _ _
  · change PFunctor.FreeM.IsChargeBound (if k = target then pure word else shake128 k) clientShaCharge 0
    split
    · exact PFunctor.FreeM.isChargeBound_pure _
    · exact queryCharge _ _

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Count actual calls on the single SHA table in the entire attempted
recovery. Each pass pays the prover's own weighted budget plus the registered
verifier overhead; the final public message-digest lookup costs one. -/
theorem registeredOneReplay_rawShaBudget (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (prover : P256Point → OracleComp Client Out) (secret : P256Scalar) (q : Nat)
    (budget : PFunctor.FreeM.IsChargeBound (prover (secret • p256Generator)) clientShaCharge q)
    (shake : ByteArray → Prefix128) (fallback : ByteArray) :
    let client := registeredOneReplay (profile := profile) pg v GT HT valid k schemaWidth nonce parsed prover
    let passCost := q + registeredVerifierShaCharge profile limbs cfg.reps
    IsQueryBoundP (lateProgram secret shake client fallback) rawShaQuery (passCost + passCost + 1) := by
  let pass := observePublicPass (profile := profile) pg v parsed (prover (secret • p256Generator))
  let cost := q + registeredVerifierShaCharge profile limbs cfg.reps
  have withinBudget (memo : ReplayMemo) : PFunctor.FreeM.IsChargeBound (tapePass pass memo) clientShaCharge cost :=
    tapePass_shaCharge _ _ _ (budget.bind fun out => registeredObserve_sha_charge (profile := profile) pg v parsed out)
  apply lateProgram_sha_budget secret shake _ fallback cost cost
  · simp only [registeredOneReplay, Signing.initSigningTape, Signing.ReplayAuxiliary.embed, simulateQ_pure, pure_bind]
    apply PFunctor.FreeM.IsChargeBound.bind (B₂ := 0) (withinBudget _)
    rintro ⟨⟨obs, log⟩, memo⟩
    dsimp only
    split <;> exact PFunctor.FreeM.isChargeBound_pure _
  · intro state
    cases state with
    | none => exact PFunctor.FreeM.isChargeBound_pure _
    | some pair =>
      rcases pair with ⟨obs, memo⟩
      change PFunctor.FreeM.IsChargeBound (freshWord >>= _) clientShaCharge cost
      have free : PFunctor.FreeM.IsChargeBound freshWord clientShaCharge 0 :=
        mapCharge (queryCharge clientShaCharge (.inl (.inl _))) _
      rw [← Nat.zero_add cost]
      apply free.bind
      intro word
      apply PFunctor.FreeM.IsChargeBound.bind (B₂ := 0) (replaceCharge _ _ _ cost (withinBudget memo))
      rintro ⟨⟨child, log⟩, afterReplay⟩
      exact PFunctor.FreeM.isChargeBound_pure _

end DeviceBinding.SharedShaReplay.ShakeFork
