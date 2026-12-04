-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkRegisteredPass

/-! # Presampling the physical signing replies for a SHAKE replay

Fix the public SHA function. The original and replay can select different
SHAKE views while sharing the coin tape and the physical signer's addressed
replies. A cached reply then has the same message digest in both passes.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec SharedShaXmd Rewinding

private def publicAnswers (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (t : ReplayAux.Domain) → ReplayAux.Range t
  | .inl (.inl key) => shaFn key
  | .inl (.inr (dst, text)) => bbsScalarView (toFieldWord (fixedExpand shaFn text dst))
  | .inr key => shake key

private theorem fixed_as_resolve {A : Type} (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp Client A) :
    fixedClient shaFn shake P = simulateQ (Signing.ReplayAuxiliary.resolve (publicAnswers shaFn shake)) P := by
  apply congrArg (fun handler => simulateQ handler P)
  funext t
  rcases t with p | ((k | ⟨dst, msg⟩) | k) <;> rfl

/-- Interpret the primitives and private coin tape while keeping the signing
table open. Its key is the ordinal and message of the request. -/
def addressedPass {A : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (world : fixedTape.World) : OracleComp Addressed ((A × SigningLog) × fixedTape.World) :=
  (Signing.fixedTapePass ((fun z : A × Signing.PassLog P256Scalar ByteArray => (z.1,z.2.2)) <$>
    (simulateQ addressPhysical (fixedClient shaFn shake P)).run (0, []))).run world

theorem fixed_tapePass {A : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (memo : ReplayMemo) :
    fixedClient shaFn shake (tapePass P memo) =
      (fun z => (z.1.1, z.1.2, z.2)) <$>
        (simulateQ Signing.Table.forward (addressedPass shaFn shake P memo.1)).run memo.2 := by
  simp only [fixed_as_resolve, tapePass, Signing.ReplayAuxiliary.forwardTapePass_fixed,
    simulateQ_map, Signing.ReplayAuxiliary.relay_fixed, addressedPass, Signing.forwardTapePass]

/-- After seeing the original output and logical signing log, the analysis
can choose a different SHAKE view and the next public client. The private
tape and addressed signer remain shared. -/
def addressedPair {A B : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) :
    OracleComp Addressed ((A × SigningLog) × (B × SigningLog)) := do
  let (original, world) ← addressedPass shaFn shake P fixedTape.empty
  let (reply, _) ← addressedPass shaFn (choose original).1 (choose original).2 world
  pure (original, reply)

def physicalPair {A B : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) :
    OracleComp Physical ((A × SigningLog) × (B × SigningLog)) := do
  let (original, memo) ← fixedClient shaFn shake (tapePass P (fixedTape.empty, fun _ => none))
  let (reply, _) ← fixedClient shaFn (choose original).1 (tapePass (choose original).2 memo)
  pure (original, reply)

theorem physicalPair_forward {A B : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) :
    physicalPair shaFn shake P choose =
      (simulateQ Signing.Table.forward (addressedPair shaFn shake P choose)).run' (fun _ => none) := by
  simp only [physicalPair, addressedPair, fixed_tapePass, simulateQ_bind, simulateQ_pure, StateT.run'_bind',
    bind_map_left]
  apply bind_congr
  rintro ⟨⟨original, world⟩, cache⟩
  apply bind_congr
  rintro ⟨⟨reply, newWorld⟩, newCache⟩
  rfl

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem forwardCoins {A : Type} (draw : ProbComp A) (cache : Signing.SigningCache P256Scalar ByteArray) :
    (simulateQ Signing.Table.forward (liftComp draw Addressed)).run cache =
      (fun a => (a, cache)) <$> liftComp draw Physical := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n cont ih =>
    simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (StateT.lift (Physical.query (.inl n)) :
      StateT (Signing.SigningCache P256Scalar ByteArray) (OracleComp Physical) _).run cache >>= _ = _
    rw [StateT.run_lift, bind_assoc]
    exact bind_congr fun v => ih v

private theorem fixedTable_of_forward {A : Type} (program : OracleComp Addressed A)
    (secret : P256Scalar) (hash : ByteArray → P256Scalar) (initialLog : SigningLog) :
    ∃ keys : List (Nat × ByteArray),
      (Signing.Table.prefill (Signing.Table.drawAt p256XModOrder p256Generator hash secret) keys (fun _ => none) >>=
        fun table => simulateQ (Signing.Table.fixed (fun k => (table k).getD none)) program) =ᵈ
        (simulateQ (Signing.signingImpl p256XModOrder p256Generator hash secret)
          ((simulateQ Signing.Table.forward program).run' (fun _ => none))).run' initialLog := by
  obtain ⟨keys, law⟩ := Signing.Table.live_fixedTable p256XModOrder p256Generator hash secret program initialLog
  exact ⟨keys, by simpa only [StateT.run'_eq, simulateQ_map, StateT.run_map, Signing.Table.live,
    Functor.map_map] using law⟩

/-- The two observed outcomes and both logical signing logs have exactly the
joint distribution obtained from one presampled reply table on a finite
set of signing addresses. Its per-message law is randomized ECDSA on the
same public SHA function, including when a replay changes its SHAKE view. -/
theorem physicalPair_fixedSigningTable {A B : Type} (secret : P256Scalar)
    (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (P : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (initialLog : SigningLog) :
    let hash := InnerDigestSigning.p256Representative ∘ shaFn
    let signer := Signing.signingImpl p256XModOrder p256Generator hash secret
    ∃ keys : List (Nat × ByteArray),
      (Signing.Table.prefill (Signing.Table.drawAt p256XModOrder p256Generator hash secret) keys (fun _ => none) >>=
        fun table => simulateQ (Signing.Table.fixed (fun k => (table k).getD none))
          (addressedPair shaFn shake P choose)) =ᵈ
        (simulateQ signer (physicalPair shaFn shake P choose)).run' initialLog := by
  simpa only [physicalPair_forward] using fixedTable_of_forward (addressedPair shaFn shake P choose) secret
    (InnerDigestSigning.p256Representative ∘ shaFn) initialLog

/-- One signing-table draw works for the entire randomized experiment.
The finite address set can depend on the sampler program, but is fixed
before its realized index. Retaining that index preserves correlations
with both outputs, including a privately drawn replacement SHAKE word. -/
theorem physicalPair_randomized_fixedSigningTable {S A B : Type} (secret : P256Scalar)
    (shaFn : ByteArray → BindingDigest) (draw : ProbComp S) (shake : S → ByteArray → Prefix128)
    (P : S → OracleComp Client A) (choose : S → A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (initialLog : SigningLog) :
    let hash := InnerDigestSigning.p256Representative ∘ shaFn
    let program : OracleComp Addressed _ := do
      let i ← liftComp draw Addressed
      Prod.mk i <$> addressedPair shaFn (shake i) (P i) (choose i)
    let physical : OracleComp Physical _ := do
      let i ← liftComp draw Physical
      Prod.mk i <$> physicalPair shaFn (shake i) (P i) (choose i)
    ∃ keys : List (Nat × ByteArray),
      (Signing.Table.prefill (Signing.Table.drawAt p256XModOrder p256Generator hash secret) keys (fun _ => none) >>=
        fun table => simulateQ (Signing.Table.fixed (fun k => (table k).getD none)) program) =ᵈ
        (simulateQ (Signing.signingImpl p256XModOrder p256Generator hash secret) physical).run' initialLog := by
  let program : OracleComp Addressed _ := do
    let i ← liftComp draw Addressed
    Prod.mk i <$> addressedPair shaFn (shake i) (P i) (choose i)
  let physical : OracleComp Physical _ := do
    let i ← liftComp draw Physical
    Prod.mk i <$> physicalPair shaFn (shake i) (P i) (choose i)
  have both : physical = (simulateQ Signing.Table.forward program).run' (fun _ => none) := by
    simp only [program, physical, physicalPair_forward, StateT.run'_eq, simulateQ_bind, StateT.run_bind,
      forwardCoins, simulateQ_map, StateT.run_map, map_bind, bind_map_left, Functor.map_map]
  simpa only [← both] using fixedTable_of_forward program secret
    (InnerDigestSigning.p256Representative ∘ shaFn) initialLog

end DeviceBinding.SharedShaReplay.ShakeFork
