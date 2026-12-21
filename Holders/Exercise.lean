-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Binding
import Socket.Credential.MultiExercise

/-! Exact play of one scheduled corruption for arbitrary signing/display
kernels. The only internal events emitted are the releases of live slots. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D k n h : ℕ} {Raw S : Type} (p : Config L N D)
    (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)]
local notation "Ch" => channel p pm pol

variable {B : Type} (hear : S → Reply L N D k n → S)
    (signer : Item L Raw → ProbComp (Option Signature))
    (present : (channel p pm pol).Message → Option (channel p pm pol).Signature → ((channel p pm pol).Nonce × (channel p pm pol).Table) →
      ProbComp ((channel p pm pol).Delivery × (channel p pm pol).Table))
    (finish : (channel p pm pol).End (Memory n h S) → Diary n L Raw → ProbComp B)
local notation "play" => Tree.play signer present finish
local notation "St" => Port.State Ch n (Memory n h S)
local notation "readOne" => takeStep (n:=n) (h:=h) (S:=S) p pm pol
local notation "ack" => endStep (h:=h) p pm pol hear

def drain (o : Fin n → Item L Raw) (r : Fin n → Signature) :
    List (Fin n) → Diary n L Raw → Diary n L Raw
  | [], j => j
  | i :: is, j => drain o r is (.release i (o i) (r i) :: j)

omit [DecidableEq (Address L N D)] in
theorem drain_rows (o : Fin n → Item L Raw) (r : Fin n → Signature) (xs : List (Fin n))
    (j : Diary n L Raw) :
    rows p pol (drain o r xs j) = rows p pol j ++ xs.map (fun i => Mixed.pack p pol (o i) (r i)) := by
  induction xs generalizing j with
  | nil => simp [drain]
  | cons i l ih => simp [drain,ih,rows]

theorem emptySweep (z : St) (d : ℕ) (v : Fin n → Option Signature) (j : Diary n L Raw)
    (off : nextSlot z.mem.job = none) :
    play (Port.compile (List.replicate d readOne ++ [ack]) z) v j =
      finish (commit hear z.mem,z.table,z.trail) j := by
  induction d with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Port.compile,Tree.play,endStep,
      pure_bind,Port.act,Port.State.out]
  | succ d ih =>
    simpa only [List.replicate_succ,List.cons_append,Port.compile,Tree.play,
      takeStep,off,pure_bind,Port.act] using ih

theorem sweep (u : Fin h) (x : BLSScalarˣ) (o : Fin n → Item L Raw) (r : Fin n → Signature)
    (d : ℕ) (z : St) (v : Fin n → Option Signature) (j : Diary n L Raw)
    (xs : List (Fin n)) (got : Bundle n) (job : z.mem.job = .batch u x xs got)
    (one : xs.Nodup) (time : xs.length ≤ d) (room : xs.length ≤ z.cap.corruptions)
    (live : ∀ i ∈ xs, z.openSlots i = some (o i) ∧ allowed p pm pol (o i) ∧ v i = some (r i)) :
    let rs := got.reverse ++ filled r xs
    play (Port.compile (List.replicate d readOne ++ [ack]) z) v j =
      finish (⟨hear z.mem.publicState (.opened x.val rs),settle z.mem.accounts u rs,.idle⟩,
        z.table,z.trail) (drain o r xs j) := by
  induction xs generalizing d z v j got with
  | nil =>
    rw [emptySweep p pm pol hear signer present finish z d v j (by simp [job,nextSlot])]
    simp [commit,job,respond,drain,filled]
  | cons i l ih =>
    cases d with
    | zero => simp at time
    | succ d =>
      obtain ⟨active,ok,read⟩ := live i (by simp)
      rw [List.replicate_succ,List.cons_append,Port.compile,Tree.play]
      have ask : (readOne).choose z.mem = pure (.corrupt i,z.mem) := by simp [takeStep,job,nextSlot]
      rw [ask,pure_bind,Port.first _ _ _ _ _ active ⟨trivial,ok⟩ (by simp at room; omega)]
      dsimp only
      simp only [Port.released,Tree.play,read]
      let z' := Port.released z ((readOne).hear z.mem) i (r i)
      have next : z'.mem.job = .batch u x l ((i,r i) :: got) := by
        simp [z',Port.released,takeStep,job,acceptOne]
      have rest : ∀ a ∈ l, z'.openSlots a = some (o a) ∧ allowed p pm pol (o a) ∧
          Function.update v i none a = some (r a) := by
        intro a ha
        have different : a ≠ i := by rintro rfl; exact (List.nodup_cons.mp one).1 ha
        simpa [z',Port.released,different] using live a (List.mem_cons_of_mem _ ha)
      have E := ih d z' (Function.update v i none) (.release i (o i) (r i) :: j)
        ((i,r i) :: got) next (List.nodup_cons.mp one).2 (by simpa using time)
        (by simp at room; change l.length ≤ z.cap.corruptions - 1; omega) rest
      simpa only [z',Port.released,takeStep,drain,filled,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
        using E

end DeviceBinding.SharpVec.WithPm.Mixed.Group
