-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeBridge

/-! # The inner device-message digest in a one-device presentation

A.7.2.8 first hashes the device message. Its outer binding preimage frames that
digest with five strings: the nonce point, transfer announcements, on-curve
first message, link first message and scalar-multiplication first messages.
A caller can ask about an arbitrary digest in the outer role, before learning
any corresponding device message. The two-role experiment permits those calls.

The logical experiment answers a new message with its digest and a table of
outer replies indexed by the remaining five strings. Native callers only see
the selected entries. The socket bridge charges both equal inner digests and
a fresh inner digest matching a prior outer prequery. This comparison assumes
ideal lazy hash roles. The table represents a distribution, and its size is
not a bound on the computation needed to implement a reduction. -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding

/-- Fixed-width octets for one parsed presentation layout (A.7.2.9).
`limbs` is the total number of signed limbs across both coordinates. -/
def BindingTail (limbs reps : Nat) :=
  (Fin 33 → Fin 256) × (Fin (81 * limbs * reps) → Fin 256) ×
  (Fin 297 → Fin 256) × (Fin 396 → Fin 256) × (Fin (462 * 128) → Fin 256)

noncomputable instance (limbs reps : Nat) : DecidableEq (BindingTail limbs reps) :=
  Classical.typeDecidableEq _

noncomputable instance (limbs reps : Nat) : Fintype (BindingTail limbs reps) := by
  unfold BindingTail
  infer_instance

variable {Message Tail Out : Type}

abbrev InnerSpec (Message Tail : Type) := Socket.TwoSpec Message BindingDigest Tail BindingDigest

/-- Read the inner hash on the output message and the outer binding hash at its actual first
message. A hash query at any pair of digest and tail is also available to the prover. -/
def withBinding (message : Out → Message) (tail : Out → Tail)
    (P : OracleComp (InnerSpec Message Tail) Out) :
    OracleComp (InnerSpec Message Tail) (Out × BindingDigest × BindingDigest) := do
  let o ← P
  let md ← (InnerSpec Message Tail).query (.inl (.inr (message o)))
  let binding ← (InnerSpec Message Tail).query (.inr (md, tail o))
  pure (o, md, binding)

private theorem withBinding_bound (message : Out → Message) (tail : Out → Tail)
    (P : OracleComp (InnerSpec Message Tail) Out) (q : Nat)
    (isInner : Bool)
    (hq : IsQueryBoundP P (fun t => if isInner then t matches .inl (.inr _) else t matches .inr _) q) :
    IsQueryBoundP (withBinding message tail P)
      (fun t => if isInner then t matches .inl (.inr _) else t matches .inr _) (q + 1) := by
  let pred : ((Nat ⊕ Message) ⊕ BindingDigest × Tail) → Prop :=
    fun t => if isInner then t matches .inl (.inr _) else t matches .inr _
  change IsQueryBoundP _ pred _ at hq ⊢
  unfold withBinding
  apply isQueryBoundP_bind hq
  intro o _
  cases isInner
  · have hm : IsQueryBoundP (liftM ((InnerSpec Message Tail).query (.inl (.inr (message o)))) : OracleComp (InnerSpec Message Tail) BindingDigest) pred 0 :=
      (isQueryBoundP_query_iff _ _ 0).2 (by simp [pred])
    apply isQueryBoundP_bind (m := 1) hm
    intro md _
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff pred _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · have hm : IsQueryBoundP (liftM ((InnerSpec Message Tail).query (.inl (.inr (message o)))) : OracleComp (InnerSpec Message Tail) BindingDigest) pred 1 :=
      (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    apply isQueryBoundP_bind (m := 0) hm
    intro md _
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff pred _ 0).2 (by simp [pred]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Compare the two-role and per-message table games for the original output and its two
hashes. The verifier contributes one call to each role. The bound also covers a prover
that queried the binding hash on digest guesses before seeing the message. -/
theorem deviceInnerDigestBridge [DecidableEq Message] [DecidableEq Tail] [Fintype Tail]
    (message : Out → Message) (tail : Out → Tail)
    (P : OracleComp (InnerSpec Message Tail) Out) (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (· matches .inl (.inr _)) qMsg)
    (hb : IsQueryBoundP P (· matches .inr _) qBinding) :
    let V := withBinding message tail P
    letI : MeasurableSpace (Out × BindingDigest × BindingDigest) := ⊤
    measureETVDist
      (Prod.fst <$> (simulateQ Socket.twoImpl V).run ((fun _ => none), (fun _ => none)))
      (Prod.fst <$> (simulateQ Socket.roImpl (Socket.translate V)).run (fun _ => none)) ≤
      (((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest := by
  dsimp only
  let V := withBinding message tail P
  let keys := fun _ : Out × BindingDigest × BindingDigest => ([] : List Message)
  let : MeasurableSpace (Out × BindingDigest × BindingDigest) := ⊤
  let : MeasurableSpace ((Out × BindingDigest × BindingDigest) × List (BindingDigest × (Tail → BindingDigest))) := ⊤
  have hm' : IsQueryBoundP V (· matches .inl (.inr _)) (qMsg + 1) := by
    simpa [V] using withBinding_bound message tail P qMsg true hm
  have hb' : IsQueryBoundP V (· matches .inr _) (qBinding + 1) := by
    simpa [V] using withBinding_bound message tail P qBinding false hb
  have h := Socket.derivedBridge (Root := BindingDigest) (I := Tail) (SubI := BindingDigest)
    keys V (qMsg + 1) (qBinding + 1) 0 (by
      convert hm' using 1; funext t; rcases t with (k | k) | k <;> rfl) (by
      convert hb' using 1; funext t; rcases t with (k | k) | k <;> rfl) (fun _ => Nat.zero_le _)
  have hp := (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans h
  simpa [keys, Socket.twoExp, Socket.tupleExp, V, Nat.cast_add, Nat.cast_mul] using hp

/-- The two-role bound specialized to the parsed widths in table A.7.2.9-1. -/
theorem deviceWireInnerDigestBridge (limbs reps : Nat)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps)
    (P : OracleComp (InnerSpec ByteArray (BindingTail limbs reps)) Out) (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (· matches .inl (.inr _)) qMsg)
    (hb : IsQueryBoundP P (· matches .inr _) qBinding) :
    let V := withBinding message tail P
    letI : MeasurableSpace (Out × BindingDigest × BindingDigest) := ⊤
    measureETVDist
      (Prod.fst <$> (simulateQ Socket.twoImpl V).run ((fun _ => none), (fun _ => none)))
      (Prod.fst <$> (simulateQ Socket.roImpl (Socket.translate V)).run (fun _ => none)) ≤
      (((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest :=
  deviceInnerDigestBridge message tail P qMsg qBinding (by
    convert hm using 1; funext t; rcases t with (k | k) | k <;> rfl) (by
    convert hb using 1; funext t; rcases t with (k | k) | k <;> rfl)

end DeviceBinding
