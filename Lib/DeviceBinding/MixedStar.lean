-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedDecoration
import Socket.Proofs.Unforge.Phase2
import Star.PosRun.Bound

/-! # The mixed verifier is the frozen socket's honest experiment -/

open OracleComp OracleSpec

namespace DeviceBinding

set_option exponentiation.threshold 1024

variable {ScalarKey DeviceKey Device Out : Type}

private def askLiftedMixed (key : ScalarKey ⊕ DeviceKey) :
    OracleComp (Star.VSpec (ScalarKey ⊕ DeviceKey) (FieldWord × Device)) (FieldWord × Device) :=
  (Star.VSpec (ScalarKey ⊕ DeviceKey) (FieldWord × Device)).query (.inr ((), key))

private theorem liftProver_collectMixed : ∀ {n : Nat} (keys : Fin n → ScalarKey ⊕ DeviceKey),
    Star.liftProver (collectMixed (Device := Device) keys) = Star.seqFin (fun i =>
      askLiftedMixed (Device := Device) (keys i))
  | 0, _ => by simp [Star.liftProver, collectMixed, Star.seqFin]
  | n + 1, keys => by
      simp only [collectMixed, Star.seqFin]
      change simulateQ Star.liftImpl _ = _
      simp only [simulateQ_bind, simulateQ_pure]
      rw [show simulateQ Star.liftImpl (askMixed (Device := Device) (keys 0)) =
              askLiftedMixed (keys 0) by simp only [askMixed, simulateQ_spec_query, Star.liftImpl]
                                         rfl]
      exact bind_congr fun _ => by
        change (Star.liftProver (collectMixed (fun i : Fin n => keys i.succ)) >>= _) = _
        rw [liftProver_collectMixed]

variable [DecidableEq ScalarKey] [DecidableEq DeviceKey] [SampleableType Device]

private theorem liveP_liftProver_empty {A : Type}
    (Q : OracleComp (MixedSpec ScalarKey DeviceKey Device) A) :
    simulateQ Socket.liveP (Star.liftProver Q) =
      simulateQ (Socket.combinedP (fun _ => none)) Q := by
  unfold Star.liftProver
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) Q
  rcases t with k | x
  · simp [Star.liftImpl, Socket.combinedP, Socket.liveP]
  · simp [Star.liftImpl, Socket.combinedP]

/-- The probability-compilation of the socket's actual `starVerifyRun` agrees with the decorated
    lazy game. This transfers the decorator to the frozen positional simulation. -/
theorem verifyDecoratedMixed_star {n : Nat} {Stmt Proof Commit : Fin n → Type}
    [DecidableEq (FieldWord × Device)]
    (S : Star.StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) :
    simulateQ Socket.wrapImpl (Star.starVerifyRun S (decorateMixed key P)) =
      verifyDecoratedMixed S key P := by
  let Q : OracleComp (MixedSpec ScalarKey DeviceKey Device)
      ((Out × (Fin n → FieldWord × Device)) × (Fin n → FieldWord × Device)) := do
    let z ← decorateMixed key P
    let omega ← collectMixed (S.hashOf · z)
    pure (z, omega)
  have hQ : Star.proveVerify S (decorateMixed key P) = Star.liftProver Q := by
    change Star.proveVerify S (decorateMixed key P) = simulateQ Star.liftImpl _
    simp only [Q, Star.proveVerify, simulateQ_bind, simulateQ_pure]
    exact bind_congr fun z => by
      change _ = (Star.liftProver (collectMixed (S.hashOf · z)) >>= _)
      rw [liftProver_collectMixed]
      rfl
  have hV : (fun z => S.accepts z.1 z.2) <$> Q = (do
      let z ← decorateMixed key P
      let omega ← collectMixed (S.hashOf · z)
      pure (S.accepts z omega)) := by
    simp only [Q, map_bind, map_pure]
  rw [Star.starVerifyRun, simulateQ_map, Socket.liveRun_wrap, hQ, liveP_liftProver_empty,
     verifyDecoratedMixed, ← hV]
  have hproj := congrArg (fun r => (fun z => S.accepts z.1.1 z.1.2) <$> r)
    (Socket.phase2_proj (fun _ => none) Q)
  simpa only [Socket.runRO, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_fst, id_eq]
    using hproj

/-- The native ideal verifier has the same success probability as the correctly decorated
    prover in the actual compact socket experiment. -/
theorem starVerifyRun_decorated_native {n : Nat} {Stmt Proof Commit : Fin n → Type}
    [DecidableEq (FieldWord × Device)]
    [UniformAnswerMeasure ((Unit →ₒ FieldWord × Device) : OracleSpec Unit)]
    (S : Star.StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (nativeAccepts : Out → (Fin n → Nat ⊕ Device) → Bool)
    (hkey : ∀ i z, S.hashOf i z = key i z.1)
    (haccept : ∀ o a, S.accepts (o, a) a =
      nativeAccepts o (fun i => mixedReply (key i o) (a i))) :
    Star.starVerifyRun S (decorateMixed key P) =ᵈ
      ((fun z => nativeAccepts z.1 z.2) <$>
        (Prod.fst <$> (simulateQ nativeMixedImpl (scanNativeMixed key P)).run
          ((fun _ => none), (fun _ => none)))) := by
  refine (Socket.wrapImpl_evalDistEq _).symm.trans ?_
  rw [verifyDecoratedMixed_star]
  exact verifyDecoratedMixed_native S key P nativeAccepts hkey haccept

omit [DecidableEq ScalarKey] [DecidableEq DeviceKey] [SampleableType Device] in
/-- The frozen syntactic bound counts both decoration and verifier address reads. -/
theorem proveVerify_decorated_queryBound {n : Nat} {Stmt Proof Commit : Fin n → Type}
    (S : Star.StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (q : Nat) (hq : IsQueryBoundP P (fun t => isNativeMixedQuery t = true) q) :
    IsQueryBoundP (Star.proveVerify S (decorateMixed key P))
      (fun t => t.isRight = true) (q + n + n) :=
  Star.proveVerify_isQueryBoundP S _ (decorateMixed_queryBound key P q hq)

end DeviceBinding
