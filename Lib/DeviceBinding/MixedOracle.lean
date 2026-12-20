-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedChallenge
import Star.Oracle

/-! # Query-accounted translation of the ideal mixed oracle

Scalar keys already include their H2S domain. Device keys are the keys of the
ideal tuple interface, before the padding used in the compact socket. A native
query sees a scalar residue or a device tuple. Its translation makes one common
query at the corresponding sum key and returns only the native view. The
adversary's own coins pass through the translation.

The decoration step queries the output addresses in verifier order. There is
one additional prover query per output slot. With four slots, a prover bound
`q` becomes `q + 4`, and the ordinary socket bound for the prover followed by
verification is `q + 8`. Repeated addresses reuse the cached answer in the
lazy oracle experiment.

This step follows the device-derived bridge. Translating logical device keys
to the concrete binding preimages can identify distinct messages on an inner
SHA-256 collision. That event is separate from fresh binding-digest collisions
and derivation prequeries in the derived bridge.
-/

open OracleComp OracleSpec

namespace DeviceBinding

variable {ScalarKey DeviceKey Out Device : Type}

abbrev NativeMixedSpec (ScalarKey DeviceKey Device : Type) :=
  unifSpec + (ScalarKey →ₒ Nat) + (DeviceKey →ₒ Device)

abbrev MixedSpec (ScalarKey DeviceKey Device : Type) :=
  Star.ProverSpec (ScalarKey ⊕ DeviceKey) (FieldWord × Device)

/-- The native view of each profile address. -/
def mixedReply (key : ScalarKey ⊕ DeviceKey) (answer : FieldWord × Device) :
    Nat ⊕ Device :=
  match key with
  | .inl _ => .inl (bbsScalarView answer.1)
  | .inr _ => .inr answer.2

/-- Query the common oracle at one profile address. -/
def askMixed (key : ScalarKey ⊕ DeviceKey) :
    OracleComp (MixedSpec ScalarKey DeviceKey Device) (FieldWord × Device) :=
  (MixedSpec ScalarKey DeviceKey Device).query (.inr key)

/-- Route coins unchanged and pass only the indicated native projection to the adversary. -/
def translateMixedImpl : QueryImpl (NativeMixedSpec ScalarKey DeviceKey Device)
    (OracleComp (MixedSpec ScalarKey DeviceKey Device)) :=
  fun t => match t with
  | .inl (.inl k) => (MixedSpec ScalarKey DeviceKey Device).query (.inl k)
  | .inl (.inr key) => (fun a => bbsScalarView a.1) <$> askMixed (.inl key)
  | .inr key => Prod.snd <$> askMixed (.inr key)

/-- Translate an adaptive native program against the padded oracle. -/
def translateMixed (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) :
    OracleComp (MixedSpec ScalarKey DeviceKey Device) Out := simulateQ translateMixedImpl P

/-- Count both native scalar and native device queries. -/
def isNativeMixedQuery (t : (Nat ⊕ ScalarKey) ⊕ DeviceKey) : Bool :=
  match t with
  | .inl (.inl _) => false
  | _ => true

/-- One translated native interface query uses one common oracle call. -/
theorem translateMixed_queryBound
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (q : Nat) (hq : IsQueryBoundP P (fun t => isNativeMixedQuery t = true) q) :
    IsQueryBoundP (translateMixed P) (fun t => t.isRight = true) q := by
  refine IsQueryBoundP.simulateQ_of_step hq (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with (k | key) | key
    · simp [isNativeMixedQuery] at ht
    · simp only [translateMixedImpl, isQueryBoundP_map_iff, askMixed]
      exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
    · simp only [translateMixedImpl, isQueryBoundP_map_iff, askMixed]
      exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
  · rcases t with (k | key) | key
    · exact (isQueryBoundP_query_iff _ _ 0).2 fun h => by simp at h
    · simp [isNativeMixedQuery] at ht
    · simp [isNativeMixedQuery] at ht

/-- Read the answers used to decorate a proof output at its deterministic profile addresses. -/
def collectMixed {n : Nat} (keys : Fin n → ScalarKey ⊕ DeviceKey) :
    OracleComp (MixedSpec ScalarKey DeviceKey Device) (Fin n → FieldWord × Device) :=
  Star.seqFin fun i => askMixed (keys i)

theorem collectMixed_queryBound : ∀ {n : Nat}
    (keys : Fin n → ScalarKey ⊕ DeviceKey),
    IsQueryBoundP (collectMixed (Device := Device) keys) (fun t => t.isRight = true) n
  | 0, _ => isQueryBoundP_pure _ _ 0
  | n + 1, keys => by
      simp only [collectMixed, Star.seqFin]
      have h : IsQueryBoundP (askMixed (Device := Device) (keys 0))
          (fun t => t.isRight = true) 1 :=
        (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
      refine (isQueryBoundP_bind (m := n) h (fun _ _ => ?_)).mono (by omega)
      exact isQueryBoundP_bind (collectMixed_queryBound (fun i => keys i.succ))
        (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Add the actual common answer at each output address, even when the native prover
had left that address for the verifier to query first. -/
def decorateMixed {n : Nat} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) :
    OracleComp (MixedSpec ScalarKey DeviceKey Device) (Out × (Fin n → FieldWord × Device)) := do
  let o ← translateMixed P
  let values ← collectMixed fun i => key i o
  pure (o, values)

/-- Use `q + n` as the prover's bound in the frozen compact socket. -/
theorem decorateMixed_queryBound {n : Nat} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (q : Nat) (hq : IsQueryBoundP P (fun t => isNativeMixedQuery t = true) q) :
    IsQueryBoundP (decorateMixed key P) (fun t => t.isRight = true) (q + n) := by
  unfold decorateMixed
  refine isQueryBoundP_bind (translateMixed_queryBound P q hq) (fun o _ => ?_)
  exact (isQueryBoundP_bind (collectMixed_queryBound (fun i => key i o))
    (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

end DeviceBinding
