-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkSettledTape

/-! Joint response-table law for adaptive choice of the replacement challenge
table, with the original input, original result, and replay result retained. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec Rewinding SharedShaXmd

private def twoReads {K A : Type} (k : K) (choose : A → K) :
    OracleComp (unifSpec + rerunSpec K A) (A × A) := do
  let a ← (unifSpec + rerunSpec K A).query (.inr k)
  let b ← (unifSpec + rerunSpec K A).query (.inr (choose a))
  pure (a,b)

private theorem pairWorld_eager {K A : Type} [Finite K] (run : K → ProbComp A)
    (k : K) (choose : A → K) :
    (do let (a,w) ← (fixedTape.runWorld run k).run fixedTape.empty
        let (b,_) ← (fixedTape.runWorld run (choose a)).run w
        pure (a,b)) =ᵈ
      ((fun F => (F k, F (choose (F k)))) <$> fixedTape.eagerTable run) := by
  have law := (fixedTape.attempt_eagerTable run (twoReads k choose)).map Prod.fst
  simpa only [twoReads, ResetPolicy.attempt, ResetPolicy.rerun, ResetPolicy.runWorld, counted,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_map, map_bind, bind_map_left,
    Function.comp_def, Functor.map_map, simulateQ_pure, StateT.run_pure, pure_bind, map_pure, bind_assoc,
    QueryImpl.add_apply_inr, StateT.run_mk, bind_pure_comp, simulateQ_map, StateT.run_modify] using law

theorem addressedPass_fixedWorld {A : Type} (replies : Replies) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client A) (words : DigestWords) (w : fixedTape.World) :
    simulateQ (Signing.Table.fixed replies) (addressedPass shaFn (joinedShake outside words) P w) =
      (fixedTape.runWorld (signedFamily replies shaFn outside P) words).run w := by
  rw [addressedPass, Signing.fixedTapePass_fixed]
  unfold ResetPolicy.runWorld
  simp only [StateT.run_mk, signedFamily, signedCoins, simulateQ_map]

theorem addressedPair_eager {A : Type} (replies : Replies) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client A) (words : DigestWords)
    (pick : A × SigningLog → DigestWords) :
    simulateQ (Signing.Table.fixed replies) (addressedPair shaFn (joinedShake outside words) P
      (fun z => (joinedShake outside (pick z),P))) =ᵈ
    ((fun F => (F words, F (pick (F words)))) <$> fixedTape.eagerTable (signedFamily replies shaFn outside P)) := by
  simpa only [addressedPair, simulateQ_bind, simulateQ_pure, addressedPass_fixedWorld] using
    pairWorld_eager (signedFamily replies shaFn outside P) words pick

private theorem fixedIndependent {A : Type} (replies : Replies) (draw : ProbComp A) :
    simulateQ (Signing.Table.fixed replies) (liftComp draw Addressed) = draw := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind]
    change simulateQ (Signing.Table.fixed replies) (liftM (Addressed.query (.inl n))) >>= _ = _
    rw [simulateQ_spec_query]
    exact bind_congr ih

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Two physical signed passes have exactly the response-table law used in
the replay count. The genuine randomized signer for the fixed SHA function
is present in both passes. Both response tables are sampled before the
external index that chooses the original and the replacement; the latter
may also depend on the complete original response and logical signing log. -/
theorem physicalPair_eager {S A : Type} (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client A) (draw : ProbComp S)
    (start : S → DigestWords) (next : S → A × SigningLog → DigestWords) (initialLog : SigningLog) :
    let hash := InnerDigestSigning.p256Representative ∘ shaFn
    let physical : OracleComp Physical _ := do
      let i ← liftComp draw Physical
      Prod.mk i <$> physicalPair shaFn (joinedShake outside (start i)) P (fun z => (joinedShake outside (next i z),P))
    ∃ keys : List (Nat × ByteArray),
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator hash secret) physical).run' initialLog =ᵈ
        (do let table ← Signing.Table.prefill (Signing.Table.drawAt p256XModOrder p256Generator hash secret) keys (fun _ => none)
            let F ← fixedTape.eagerTable (signedFamily (fun k => (table k).getD none) shaFn outside P)
            let i ← draw
            let a := F (start i)
            pure (i,a,F (next i a))) := by
  obtain ⟨keys, law⟩ := physicalPair_randomized_fixedSigningTable secret shaFn draw
    (fun i => joinedShake outside (start i)) (fun _ => P) (fun i z => (joinedShake outside (next i z),P)) initialLog
  refine ⟨keys, law.symm.trans ?_⟩
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro table _
  let replies : Replies := fun k => (table k).getD none
  let family := fixedTape.eagerTable (signedFamily replies shaFn outside P)
  let result := fun (i : S) (F : DigestWords → A × SigningLog) => (i,F (start i),F (next i (F (start i))))
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap draw family (fun i F => pure (result i F)))
  simp only [simulateQ_bind, fixedIndependent]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro i _
  have pair := (addressedPair_eager replies shaFn outside P (start i) (next i)).map (Prod.mk i)
  simp only [simulateQ_map]
  apply pair.trans
  rw [Functor.map_map]
  change ((fun F => result i F) <$> family) =ᵈ (family >>= fun F => pure (result i F))
  rw [map_eq_bind_pure_comp]
  rfl

end DeviceBinding.SharedShaReplay.ShakeFork
