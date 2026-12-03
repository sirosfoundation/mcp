-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigest
import DeviceBinding.SigningProver
import DeviceBinding.P256

/-! # One inner digest for binding and randomized signing

The public calls are the message digest and the outer binding oracle. A signing
request reads the same message-digest interface and privately draws a fresh
signature for that digest. The signature log records the original message.
The verifier's suffix queries the same message-digest interface before it reads
the outer binding oracle. Both calls are part of the comparison budget.
-/

namespace DeviceBinding.InnerDigestSigning

open OracleComp OracleSpec ENNReal

variable {Msg Tail F Out : Type}

abbrev Spec (Msg Tail F : Type) := InnerSpec Msg Tail + (Msg →ₒ Option (Signing.Signature F))

/-- The signer receives the exact inner digest. Its private draws stay in the coin port. -/
def impl (draw : BindingDigest → ProbComp (Option (Signing.Signature F))) :
    QueryImpl (Spec Msg Tail F) (StateT (Signing.PassLog F Msg) (OracleComp (InnerSpec Msg Tail)))
  | .inl t => StateT.lift ((InnerSpec Msg Tail).query t)
  | .inr msg => fun st => do
      let digest ← (InnerSpec Msg Tail).query (.inl (.inr msg))
      let reply ← liftComp (draw digest) (InnerSpec Msg Tail)
      pure (reply, Signing.advanceLog st msg reply)

/-- The prover can request signatures, while the pass ordinal and chronological
successful signing log remain controlled by the signing interface. -/
def withSigner (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg) :
    OracleComp (InnerSpec Msg Tail) (Out × Signing.PassLog F Msg) :=
  (simulateQ (impl draw) P).run start

private def targetCall (inner : Bool) : (InnerSpec Msg Tail).Domain → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => inner
  | .inr _ => !inner

private def sourceCall (inner : Bool) : (Spec Msg Tail F).Domain → Bool
  | .inl t => targetCall inner t
  | .inr _ => inner

/-- Reading a digest explicitly and reading it to sign use one address. -/
def innerCall (t : (Spec Msg Tail F).Domain) : Bool := sourceCall (F := F) true t

private theorem privateDraw_bound {A : Type} (P : ProbComp A) (inner : Bool) :
    IsQueryBoundP (liftComp P (InnerSpec Msg Tail)) (fun t => targetCall inner t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind]
    change IsQueryBoundP
      (liftM ((InnerSpec Msg Tail).query (.inl (.inl n))) >>= fun v => liftComp (next v) _) _ 0
    refine isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 ?_) (fun v _ => ih v)
    cases inner <;> simp [targetCall]

private theorem withSigner_budget (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg)
    (inner : Bool) (q : Nat) (hq : IsQueryBoundP P (fun t => sourceCall (F := F) inner t = true) q) :
    IsQueryBoundP (withSigner draw P start) (fun t => targetCall inner t = true) q := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hq (fun t st => ?_) start
  rcases t with t | msg
  · simp only [impl, StateT.run_lift]
    refine isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff (fun a => targetCall inner a = true) t _).2 ?_)
      (fun _ _ => isQueryBoundP_pure _ _ 0)
    intro ht
    change 0 < (if targetCall inner t = true then 1 else 0)
    exact (ite_eq_left ht : (if targetCall inner t = true then 1 else 0) = 1).symm ▸ Nat.one_pos
  · change IsQueryBoundP (do
      let digest ← (liftM ((InnerSpec Msg Tail).query (.inl (.inr msg))) : OracleComp (InnerSpec Msg Tail) BindingDigest)
      let reply ← liftComp (draw digest) (InnerSpec Msg Tail)
      pure (reply, Signing.advanceLog st msg reply)) _ _
    refine isQueryBoundP_bind (m := 0)
      ((isQueryBoundP_query_iff (fun a => targetCall inner a = true) (.inl (.inr msg)) _).2 ?_) (fun digest _ => ?_)
    · intro ht
      change 0 < (if inner = true then 1 else 0)
      exact (ite_eq_left ht : (if inner = true then 1 else 0) = 1).symm ▸ Nat.one_pos
    · exact isQueryBoundP_bind (m := 0) (privateDraw_bound _ inner) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Each physical signing request consumes one digest lookup in the same
budget as the prover's explicit inner queries. -/
theorem withSigner_innerBudget (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg) (q : Nat)
    (h : IsQueryBoundP P (fun t => innerCall (F := F) t = true) q) :
    IsQueryBoundP (withSigner draw P start) (· matches .inl (.inr _)) q := by
  refine (isQueryBoundP_congr_pred (p' := fun t => targetCall true t = true) ?_).2
    (withSigner_budget draw P start true q h)
  rintro ((n | msg) | key) <;> simp [targetCall]

/-- The signer never contributes another outer binding lookup. -/
theorem withSigner_bindingBudget (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg) (q : Nat)
    (h : IsQueryBoundP P (· matches .inl (.inr _)) q) :
    IsQueryBoundP (withSigner draw P start) (· matches .inr _) q := by
  refine (isQueryBoundP_congr_pred (p' := fun t => targetCall false t = true) ?_).2
    (withSigner_budget draw P start false q ?_)
  · rintro ((n | msg) | key) <;> simp [targetCall]
  · refine (isQueryBoundP_congr_pred (p' := fun t => t matches .inl (.inr _)) ?_).2 h
    rintro (((n | msg) | key) | msg) <;> simp [sourceCall, targetCall]

/-- Separate caps for explicit digest requests and physical signing requests
sum to the digest cap used by the bridge. -/
theorem innerCall_budget (P : OracleComp (Spec Msg Tail F) Out) (qHash qSign : Nat)
    (hh : IsQueryBoundP P (· matches .inl (.inl (.inr _))) qHash)
    (hs : IsQueryBoundP P (fun t => t.isRight = true) qSign) :
    IsQueryBoundP P (fun t => innerCall (F := F) t = true) (qHash + qSign) := by
  refine (isQueryBoundP_congr_pred (p' := fun t => (t matches .inl (.inl (.inr _))) = true ∨
    t.isRight = true) ?_).2 (hh.or hs)
  rintro (((n | msg) | key) | msg) <;> simp [innerCall, sourceCall, targetCall]

/-- The SHA-256 digest word interpreted as the P-256 group-order scalar. The
word's value is the big-endian integer supplied by the byte-level SHA interface. -/
def p256Representative (digest : BindingDigest) : P256Scalar := digest.val

theorem p256Representative_val (digest : BindingDigest) :
    (p256Representative digest).val = digest.val % p256Order := ZMod.val_natCast _ _

variable [DecidableEq Msg] [DecidableEq Tail]

abbrev HashCache (Msg Tail : Type) := Socket.Cache Msg BindingDigest × Socket.Cache (BindingDigest × Tail) BindingDigest

private theorem privateDraw_run {A : Type} (P : ProbComp A) (cache : HashCache Msg Tail) :
    (simulateQ Socket.twoImpl (liftComp P (InnerSpec Msg Tail))).run cache =
      (fun a => (a, cache)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ Socket.twoImpl (liftM ((InnerSpec Msg Tail).query (.inl (.inl n))))).run cache >>= _ = _
    rw [simulateQ_spec_query, Socket.Derived.twoImpl_run_coin, bind_assoc]
    simp only [pure_bind]
    exact bind_congr ih

/-- One physical request reads the original message's digest, leaves the outer
cache alone and records each successful response by its original message. -/
theorem signingStep (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (msg : Msg) (log : Signing.PassLog F Msg) (cache : HashCache Msg Tail) :
    (simulateQ Socket.twoImpl ((impl draw (.inr msg)).run log)).run cache =
      (Socket.roStep msg).run cache.1 >>= fun z =>
        (fun reply => ((reply, Signing.advanceLog log msg reply), z.2, cache.2)) <$> draw z.1 := by
  change (simulateQ Socket.twoImpl ((liftM ((InnerSpec Msg Tail).query (.inl (.inr msg))) :
    OracleComp (InnerSpec Msg Tail) BindingDigest) >>= fun digest =>
      liftComp (draw digest) (InnerSpec Msg Tail) >>= fun reply =>
        pure (reply, Signing.advanceLog log msg reply))).run cache = _
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_pure,
    simulateQ_pure, privateDraw_run, bind_map_left]
  rw [Socket.Derived.twoImpl_run_root (H := Msg) (I := Tail) (Root := BindingDigest) (SubI := BindingDigest), bind_assoc]
  simp only [pure_bind]
  apply bind_congr
  intro z
  rw [map_eq_bind_pure_comp]
  rfl

/-- The real signed trial. Both the verifier and every signing request read
from the same lazy digest cache. The verifier contributes one call to each role. -/
noncomputable def original
    (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg)
    (message : Out → Msg) (tail : Out → Tail) :
    ProbComp ((Out × Signing.PassLog F Msg) × BindingDigest × BindingDigest) :=
  Prod.fst <$> (simulateQ Socket.twoImpl (withBinding (message ∘ Prod.fst) (tail ∘ Prod.fst)
    (withSigner draw P start))).run (fun _ => none, fun _ => none)

/-- The per-message table trial retains signing and exposes the same output and
log. Raw outer calls can prequery arbitrary inner digest values in both trials. -/
noncomputable def perMessage [Fintype Tail]
    (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg)
    (message : Out → Msg) (tail : Out → Tail) :
    ProbComp ((Out × Signing.PassLog F Msg) × BindingDigest × BindingDigest) :=
  Prod.fst <$> (simulateQ Socket.roImpl (Socket.translate (withBinding (message ∘ Prod.fst)
    (tail ∘ Prod.fst) (withSigner draw P start)))).run (fun _ => none)

/-- A live signed transcript, including the complete chronological pass log,
its output digest and its binding answer, obeys the inner-digest bridge.
`qMsg` counts explicit message lookups and all physical signing requests. -/
theorem liveBridge [Fintype Tail]
    (draw : BindingDigest → ProbComp (Option (Signing.Signature F)))
    (P : OracleComp (Spec Msg Tail F) Out) (start : Signing.PassLog F Msg)
    (message : Out → Msg) (tail : Out → Tail) (qMsg qBinding : Nat)
    (hm : IsQueryBoundP P (fun t => innerCall (F := F) t = true) qMsg)
    (hb : IsQueryBoundP P (· matches .inl (.inr _)) qBinding) :
    letI : MeasurableSpace ((Out × Signing.PassLog F Msg) × BindingDigest × BindingDigest) := ⊤
    measureETVDist (original draw P start message tail) (perMessage draw P start message tail) ≤
      (((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest := by
  exact deviceInnerDigestBridge (message ∘ Prod.fst) (tail ∘ Prod.fst) (withSigner draw P start)
    qMsg qBinding (withSigner_innerBudget draw P start qMsg hm) (withSigner_bindingBudget draw P start qBinding hb)

end DeviceBinding.InnerDigestSigning
