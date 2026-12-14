-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PriorQueries

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork AnonymousEnrollment
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8200

/-! First hits at an indirectly addressed cell. The nonce draw is independent
of the chronological setup trace. For every fixed nonce, fresh-address hits
are bounded over all adaptive calls in the continuation. -/

variable {T A : Type}

def Mentions (names : ByteArray → T → Prop) (log : RawSHA.QueryLog) (n : T) : Prop :=
  ∃ k ∈ log, names k.1 n

theorem mentions_le (draw : ProbComp T) (names : ByteArray → T → Prop)
    (unique : ∀ a n m, names a n → names a m → n = m) (ν : ℝ≥0∞)
    (point : ∀ n, Pr{let x ← draw}[x = n] ≤ ν) (log : RawSHA.QueryLog) :
    Pr{let n ← draw}[Mentions names log n] ≤ (log.length : ℝ≥0∞) * ν := by
  induction log with
  | nil => exact (prEvent_eq_zero_of_forall_not _ _ (by simp [Mentions])).trans_le zero_le
  | cons a xs ih =>
    have one : Pr{let n ← draw}[names a.1 n] ≤ ν := by
      by_cases existsN : ∃ n, names a.1 n
      · obtain ⟨n,h⟩ := existsN
        exact (prEvent_mono _ _ (fun x => x = n) (fun x hx => unique _ _ _ hx h)).trans (point n)
      · exact (prEvent_eq_zero_of_forall_not _ _ (fun n h => existsN ⟨n,h⟩)).trans_le zero_le
    refine (prEvent_mono _ _ (fun n => names a.1 n ∨ Mentions names xs n) ?_).trans
      ((prEvent_or_le ..).trans ((add_le_add one ih).trans_eq (by simp [add_mul,add_comm])))
    rintro n ⟨u,mem,fits⟩
    rcases List.mem_cons.mp mem with rfl | m
    · exact .inl fits
    · exact .inr ⟨_,m,fits⟩

theorem length_pre (P : OracleComp RawSHA A) (H : PublicSHA) (p : ℕ)
    (cost : IsQueryBoundP P (fun _ => True) p) : (tableQueryLog P H).length ≤ p := by
  induction P using OracleComp.inductionOn generalizing p with
  | pure _ => exact Nat.zero_le _
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at cost
    have pos := cost.1.resolve_left (by simp)
    have tail := ih (H k) (p-1) (cost.2 _)
    rw [tableQueryLog_query_bind,List.length_cons]
    omega

def priorCharge (p q : ℕ) (ν : ℝ≥0∞) :=
  (p : ℝ≥0∞) * ν + ((q+1 : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))

variable {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n) (F : Finset ByteArray)
abbrev TableTape (F : Finset ByteArray) (n : ℕ) := (↥F → BindingDigest) × Words n
local notation "Tape" => (TableTape F n)
local notation "Table(" w ")" => sha C number (FieldCells.extend F (Prod.fst w)) (Prod.snd w)

/-- The names and targets are roles, not guesses of the retained transcript.
The output predicate may depend on the full table. Both implications need
only hold on the event being bounded. -/
theorem firstHit_le {Y : T → A → Type}
    (P : OracleComp RawSHA A) (Q : (t : T) → (a : A) → OracleComp RawSHA (Y t a))
    (key : (t : T) → Saved (Y t) → ByteArray)
    (event : T → PublicSHA → Prop)
    (names : ByteArray → T → Prop) (unique : ∀ a t u, names a t → names a u → t = u)
    (fits : ByteArray → BindingDigest → Prop)
    (single : ∀ a d e, fits a d → fits a e → d = e)
    (onHit : ∀ t H, event t H →
      let k := key t (run (both P (Q t)) H)
      names k t ∧ ∃ a ∈ tableQueryLog P H, fits a.1 (H k))
    (p q : ℕ) (early : IsQueryBoundP P (fun _ => True) p)
    (late : ∀ t a, IsQueryBoundP (Q t a) (fun _ => True) q)
    (covers : ∀ t, AllQueriesSatisfy (queried (both P (Q t)) (key t)) (· ∈ F))
    (draw : ProbComp T) (ν : ℝ≥0∞) (point : ∀ t, Pr{let x ← draw}[x = t] ≤ ν) :
    Pr{let z ← (do let t ← draw
                   let w ← $ᵗ Tape
                   pure (t,w))}[event z.1 Table(z.2)] ≤ priorCharge p q ν := by
  let old := fun z : T × Tape => Mentions names (tableQueryLog P Table(z.2)) z.1
  let fresh := fun z : T × Tape => FreshHit (key z.1) fits
    (run (queried (both P (Q z.1)) (key z.1)) Table(z.2))
  refine (prEvent_mono _ _ (fun z => old z ∨ fresh z) ?_).trans
    ((prEvent_or_le ..).trans (add_le_add ?_ ?_))
  · rintro ⟨t,w⟩ hit
    let H := Table(w)
    let k := key t (run (both P (Q t)) H)
    obtain ⟨hn,addr⟩ := onHit t H hit
    by_cases prior : Prior k (tableQueryLog P H)
    · obtain ⟨a,mem,eq⟩ := prior
      exact .inl ⟨a,mem,eq.symm ▸ hn⟩
    right
    have fixed : run (queried (both P (Q t)) (key t)) H = (run (both P (Q t)) H,H k) := by
      simp only [queried,execute_bind]
      rfl
    change FreshHit (key t) fits (run (queried (both P (Q t)) (key t)) H)
    unfold FreshHit
    rw [fixed]
    have log : (run (both P (Q t)) H).2.1 = tableQueryLog P H := by rw [both_exact]
    simp only [log]
    exact ⟨prior,addr⟩
  · rw [(OracleComp.EvalDistEq.bind_bind_swap draw ($ᵗ Tape)
        (fun t w => pure (t,w))).prEvent_eq old]
    apply prEvent_bind_le_of_forall_le
    intro w
    rw [bind_pure_comp,prEvent_map]
    exact (mentions_le draw names unique ν point (tableQueryLog P Table(w))).trans
      (mul_le_mul' (Nat.cast_le.mpr (length_pre P _ _ early)) le_rfl)
  · apply prEvent_bind_le_of_forall_le
    intro t
    rw [bind_pure_comp,prEvent_map]
    have exactLaw := (physical_raw_marginal C number F _ (covers t)).prEvent_eq (FreshHit (key t) fits)
    simp only [prEvent_map] at exactLaw
    exact exactLaw.trans_le (freshHit_le P (Q t) (key t) fits single p q early (late t))


end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
