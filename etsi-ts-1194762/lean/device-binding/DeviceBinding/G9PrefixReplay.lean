-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RegisteredWireRecovery
import DeviceBinding.G9SchemaReadback

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

/-! One raw SHA port. Record the *reached* query path, including repetitions, in order.
The retained value may include private issuer state. Only the continuation gets
the nonce. The observation type may depend on the sampled setup. -/

variable {A : Type} {B : A → Type}

def recordRead : QueryImpl RawSHA (StateT RawSHA.QueryLog (OracleComp RawSHA)) :=
  fun key log => do
    let x ← RawSHA.query key
    pure (x, log ++ [⟨key, x⟩])

def record (P : OracleComp RawSHA A) (log : RawSHA.QueryLog := []) :=
  (simulateQ recordRead P).run log

private theorem read_step (t : ByteArray) (log : RawSHA.QueryLog) :
    (recordRead t).run log = (do
      let x ← RawSHA.query t
      pure (x, log ++ [⟨t,x⟩])) := rfl

theorem execute_bind {X Y : Type} (P : OracleComp RawSHA X) (k : X → OracleComp RawSHA Y)
    (H : PublicSHA) :
    run (P >>= k) H = run (k (run P H)) H := by
  unfold run
  rw [simulateQ_bind]
  rfl

theorem execute_map {X Y : Type} (P : OracleComp RawSHA X) (f : X → Y) (H : PublicSHA) :
    run (f <$> P) H = f (run P H) := by
  unfold run
  rw [simulateQ_map]
  rfl

theorem record_exact (P : OracleComp RawSHA A) (H : PublicSHA) (log : RawSHA.QueryLog) :
    run (record P log) H = (run P H, log ++ tableQueryLog P H) := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure a => simp [record,run]; rfl
  | query_bind t next ih =>
    simp only [record,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,read_step,
      bind_assoc,pure_bind,tableQueryLog_query_bind]
    have step := ih (H t) (log ++ [⟨t,H t⟩])
    simp only [run,simulateQ_bind,simulateQ_spec_query]
    exact step.trans (congrArg (Prod.mk (run (next (H t)) H)) (List.append_assoc _ _ _))

theorem record_budget (P : OracleComp RawSHA A) (log : RawSHA.QueryLog)
    (q : Nat) (cost : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (record P log) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing log q with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    simp only [record,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,read_step,
      bind_assoc,pure_bind]
    rw [isQueryBoundP_query_bind_iff] at cost ⊢
    exact ⟨cost.1, fun x => ih x _ _ (cost.2 x)⟩

def Prior (key : ByteArray) (log : RawSHA.QueryLog) : Prop :=
  ∃ q ∈ log, q.1 = key

theorem stable_record (P : OracleComp RawSHA A) (H : PublicSHA)
    (key : ByteArray) (w : BindingDigest)
    (free : ¬ Prior key (tableQueryLog P H)) :
    tableQueryLog P (Function.update H key w) = tableQueryLog P H ∧
    run P (Function.update H key w) = run P H := by
  induction P using OracleComp.inductionOn with
  | pure a => exact ⟨rfl,rfl⟩
  | query_bind t next ih =>
    rw [tableQueryLog_query_bind] at free
    have ne : t ≠ key := fun eq => free ⟨_,List.mem_cons_self,eq⟩
    have rest := ih (H t) (fun ⟨q,h,e⟩ => free ⟨q,List.mem_cons_of_mem _ h,e⟩)
    simp only [tableQueryLog_query_bind, Function.update_of_ne ne, rest.1]
    simpa [run, Function.update_of_ne ne] using rest.2

abbrev Saved (B : A → Type) := (a : A) × RawSHA.QueryLog × B a

def both (pre : OracleComp RawSHA A) (post : (a : A) → OracleComp RawSHA (B a)) :
    OracleComp RawSHA (Saved B) := do
  let z ← record pre
  let b ← post z.1
  pure ⟨z.1,z.2,b⟩

theorem both_exact (pre : OracleComp RawSHA A) (post : (a : A) → OracleComp RawSHA (B a))
    (H : PublicSHA) :
    run (both pre post) H =
      ⟨run pre H, tableQueryLog pre H, run (post (run pre H)) H⟩ := by
  unfold both
  rw [execute_bind, record_exact,List.nil_append,execute_bind]
  rfl

/-- On a permitted change one may resume the continuation alone. The prefix
value and the transcript are literally the ones from the original execution. -/
theorem resume (pre : OracleComp RawSHA A) (post : (a : A) → OracleComp RawSHA (B a))
    (H : PublicSHA) (key : ByteArray) (w : BindingDigest)
    (free : ¬ Prior key (run (both pre post) H).2.1) :
    let z := run (both pre post) H
    let H' := Function.update H key w
    run (both pre post) H' =
      (⟨z.1,z.2.1,run (post z.1) H'⟩ : Saved B) := by
  rw [both_exact] at free
  obtain ⟨ht,hv⟩ := stable_record pre H key w free
  dsimp only
  rw [both_exact, both_exact, ht, hv]

theorem both_budget (pre : OracleComp RawSHA A) (post : (a : A) → OracleComp RawSHA (B a))
    (p q : Nat) (early : IsQueryBoundP pre (fun _ => True) p)
    (late : ∀ a, IsQueryBoundP (post a) (fun _ => True) q) :
    IsQueryBoundP (both pre post) (fun _ => True) (p+q) := by
  apply isQueryBoundP_bind (record_budget pre [] p early)
  intro z _
  rw [bind_pure_comp,isQueryBoundP_map_iff]
  exact late _

/-- Only the original BBS B1 cell changes. A previously read address is
reported as unavailable, with the original output still present. -/
def replayBbs (pre : OracleComp RawSHA A) (post : (a : A) → OracleComp RawSHA (B a))
    (message : Saved B → ByteArray) (H : PublicSHA) (w : BindingDigest) :
    Saved B × Option (Saved B) :=
  let z := run (both pre post) H
  let text := message z
  (z, if Prior (cell H 0 text) z.2.1 then none else
    some ⟨z.1,z.2.1,run (post z.1) (changeFirst H 0 text w)⟩)

theorem replayBbs_exact (pre : OracleComp RawSHA A) (post : (a : A) → OracleComp RawSHA (B a))
    (message : Saved B → ByteArray) (H : PublicSHA) (w : BindingDigest) :
    let z := run (both pre post) H
    let pivot := cell H 0 (message z)
    let H' := changeFirst H 0 (message z) w
    let pair := replayBbs pre post message H w
    pair.1 = z ∧
    (pair.2 = none ↔ Prior pivot z.2.1) ∧
    (¬ Prior pivot z.2.1 →
      run pre H' = z.1 ∧ tableQueryLog pre H' = z.2.1 ∧
      pair.2 = some (run (both pre post) H')) := by
  intro z pivot H' pair
  refine ⟨rfl, ?_, ?_⟩
  · simp [pair,replayBbs,pivot,z]
  intro free
  have saved : z.2.1 = tableQueryLog pre H :=
    congrArg (fun t : Saved B => t.2.1) (both_exact pre post H)
  have off : ¬ Prior pivot (tableQueryLog pre H) := saved ▸ free
  obtain ⟨traceEq,preEq⟩ := stable_record pre H pivot w off
  have resumed := resume pre post H pivot w free
  refine ⟨preEq.trans ?_,traceEq.trans ?_,?_⟩
  · simp only [z,both_exact]
  · exact saved.symm
  change (if Prior pivot z.2.1 then none else
    some (⟨z.1,z.2.1,run (post z.1) H'⟩ : Saved B)) = _
  rw [ite_eq_right free]
  exact congrArg some resumed.symm

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
