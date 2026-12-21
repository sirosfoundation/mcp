-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Controller

/-! No public continuation between individual releases. The complete buffer
is handed over once, in increasing slot order. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {n h : ℕ} (owner : Fin n → Fin h) (b : Accounts n h)
    (u : Fin h) (x : BLSScalarˣ)

theorem over_cap (key : b.keys u = some x) (new : b.released u = none)
    (tooMany : b.credit < (roster owner b u).length) :
    startBatch owner b u = .deny := by
  simp [startBatch,key,new,Nat.not_le.mpr tooMany]

theorem cached (key : b.keys u = some x) (rs : Bundle n) :
    startBatch owner (settle b u rs) u = .cached x rs ∧
    available (settle b u rs) u = none ∧
    ∀ v, v ≠ u → available (settle b u rs) v = available b v := by
  simp [startBatch,settle,available,key]
  intro v hv
  simp only [Function.update_of_ne hv]

theorem no_credentials (key : b.keys u = some x) (fresh : b.released u = none)
    (empty : roster owner b u = []) :
    startBatch owner b u = .batch u x [] [] := by
  simp [startBatch,key,fresh,empty]

section
variable {L N D k : ℕ} {Raw S : Type} (p : Config L N D)
    (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)]
local notation "Ch" => channel p pm pol

variable (s : S) (hear : S → Reply L N D k n → S)

def filled (rs : Fin n → Signature) (xs : List (Fin n)) : Bundle n :=
  xs.map fun i => (i,rs i)

def feed (rs : Fin n → Signature) : ℕ → Memory n h S → Memory n h S
  | 0, t => t
  | m+1, t =>
    let r : (Ch).Answer := match nextSlot t.job with
      | some i => .secret (rs i)
      | none => .skipped
    feed rs m ((takeStep p pm pol).hear t r)

theorem ready (rs : Fin n → Signature) (todo : List (Fin n)) (got : Bundle n)
    (m : ℕ) (size : todo.length ≤ m) :
    feed p pm pol rs m ⟨s,b,.batch u x todo got⟩ =
      ⟨s,b,.batch u x [] ((filled rs todo).reverse ++ got)⟩ := by
  induction m generalizing todo got with
  | zero =>
    have : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    rfl
  | succ m ih =>
    cases todo with
    | nil =>
      exact ih [] got (by simp)
    | cons i l =>
      have e := ih l ((i,rs i) :: got) (by simpa using size)
      simp only [filled,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact e

theorem batch_exact (rs : Fin n → Signature)
    (key : b.keys u = some x) (fresh : b.released u = none)
    (room : (roster owner b u).length ≤ b.credit) :
    let sent := filled rs (roster owner b u)
    let z := feed p pm pol rs n (⟨s,b,startBatch owner b u⟩ : Memory n h S)
    z.publicState = s ∧ z.accounts = b ∧
    commit hear z = ⟨hear s (.opened x.val sent),settle b u sent,.idle⟩ ∧
    (∀ i, (i,rs i) ∈ sent ↔ owner i = u ∧ b.enrolled i = true) ∧
    sent.length = (roster owner b u).length ∧
    (sent.map Prod.fst).Nodup := by
  have E : startBatch owner b u = .batch u x (roster owner b u) [] := by
    simp [startBatch,key,fresh,room]
  dsimp only
  rw [E, ready b u x p pm pol s rs _ _ n (once owner b u).2]
  refine ⟨rfl,rfl,?_,?_,by simp [filled],?_⟩
  · simp [commit,respond]
  · intro i
    simp [filled,mem_roster]
  · simpa [filled,Function.comp_def] using (once owner b u).1

theorem silent (t : Memory n h S) (a : (Ch).Answer) :
    ((takeStep p pm pol).hear t a).publicState = t.publicState ∧
    ((takeStep p pm pol).hear t a).accounts = t.accounts := by
  cases a <;> exact ⟨rfl,rfl⟩

omit [DecidableEq (Address L N D)] in
theorem no_partial (i : Fin n) (is : List (Fin n)) (got : Bundle n) :
    commit hear ⟨s,b,.batch u x (i :: is) got⟩ = ⟨hear s .unavailable,b,.idle⟩ := rfl
end

end DeviceBinding.SharpVec.WithPm.Mixed.Group
