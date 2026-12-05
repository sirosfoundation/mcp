-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryCommonBounds
import DeviceBinding.ShakeForkObservedPass
import DeviceBinding.ShakeForkOriginalLaw

/-! The auxiliary family and the physical bit-replay experiment have the
same original response and logical signing log at each fixed SHA table.
Choose the actual original tape pass as the common client, so extraction
can retain that pass's logical log independently of the external log. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

theorem signedOutputs_marginal {limbs reps : Nat} {A : Type}
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) (world : World limbs reps) :
    (fun F => F world) <$> signedOutputs outside secret shake P log =ᵈ
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ sha outside world) secret)
        (fixedClient (sha outside world) shake P)).run log := by
  let prog := lowerRaw (compileMarked secret shake P log)
  let family := fun w : World limbs reps => simulateQ (Signing.Table.fixed (sha outside w)) prog
  refine (ResetPolicy.eagerTable_marginal fixedTape family world).trans ?_
  change (do (simulateQ (coins (S := Unit)) (family world)).run' (← pure ())) =ᵈ _
  rw [StateT.run'_eq, Star.coins_run_any, Functor.map_map]
  simp [family,prog,compileFixed]

def originalClient {A : Type} (P : OracleComp Client A) : OracleComp Client (A × SigningLog) :=
  Prod.fst <$> tapePass P (fixedTape.empty, fun _ => none)

/-- The scored first output and its logical signing log have the law of the original physical pass. -/
theorem physical_pair_original {A B : Type} (table : ByteArray → BindingDigest) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (P : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (log : SigningLog) :
    let handler := Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret
    (Prod.fst <$> (simulateQ handler (fixedClient table shake (originalClient P))).run log) =ᵈ
      Prod.fst <$> (simulateQ handler (physicalPair table shake P choose)).run' log := by
  intro handler
  simp only [originalClient, physicalPair, fixedClient, simulateQ_map, StateT.run_map, StateT.run'_eq,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, Functor.map_map, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  apply _root_.EvalDistEq.bind_right
  rintro ⟨⟨original,memo⟩,afterFirst⟩
  exact (OracleComp.EvalDistEq.bind_const _ (pure original)).symm

/-- The child may be chosen adaptively and make further physical signing
calls. Projecting the original response and its logical signing log gives
the same law as scoring that original client in the auxiliary family.
This projection deliberately omits the final external log after the child. -/
theorem physical_original_marginal {limbs reps : Nat} {A B : Type} (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (log : SigningLog)
    (world : World limbs reps) :
    (fun F => (F world).1) <$> signedOutputs outside secret shake (originalClient P) log =ᵈ
      Prod.fst <$> (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ sha outside world) secret)
        (physicalPair (sha outside world) shake P choose)).run' log := by
  let table := sha outside world
  let handler := Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret
  have observed := (signedOutputs_marginal outside secret shake (originalClient P) log world).map Prod.fst
  simp only [Functor.map_map, Function.comp_def] at observed
  refine observed.trans ?_
  change (Prod.fst <$> (simulateQ handler (fixedClient table shake (originalClient P))).run log) =ᵈ
    Prod.fst <$> (simulateQ handler (physicalPair table shake P choose)).run' log
  exact physical_pair_original table secret shake P choose log

private theorem weighted_query (t : Client.Domain) :
    PFunctor.FreeM.IsChargeBound (Client.query t : OracleComp Client _) clientShaCharge (clientShaCharge t) := by
  rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
  change 0 + clientShaCharge t ≤ clientShaCharge t
  simp

private theorem weighted_map {A B : Type} {P : OracleComp Client A} {q : Nat}
    (h : PFunctor.FreeM.IsChargeBound P clientShaCharge q) (f : A → B) :
    PFunctor.FreeM.IsChargeBound (f <$> P) clientShaCharge q := by
  rw [map_eq_bind_pure_comp]
  exact h.bind (B₂ := 0) fun a => PFunctor.FreeM.isChargeBound_pure (f a)

/-- The same logged original client satisfies the weighted SHA budget used
by the common-original count. Logging contributes no additional public read. -/
theorem originalClient_budget {A : Type} (P : OracleComp Client A) (q : Nat)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    PFunctor.FreeM.IsChargeBound (originalClient P) clientShaCharge q := by
  rw [originalClient,tapePass_original]
  apply weighted_map
  apply budget.run_liftM
  intro t st
  rcases t with (n | msg) | key
  · exact weighted_map (weighted_query (.inl (.inl n))) (fun a => (a,st))
  · exact weighted_map (weighted_query (.inl (.inr msg))) (fun a => (a,Signing.advanceLog st msg a))
  · exact weighted_map (weighted_query (.inr key)) (fun a => (a,st))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
