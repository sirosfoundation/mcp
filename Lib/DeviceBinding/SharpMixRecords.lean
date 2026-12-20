-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixProjection

/-! Real entitled records preserve the actual issued signatures in each successful direct or disclosed row. The reporter game compares their holder points and vectors. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)

variable {n : ℕ}
abbrev Diary (n L : ℕ) (Raw : Type) := MultiUser.Journal n (Item L Raw) Signature
def rows : Diary n L Raw → Log L Raw
  | [] => []
  | .direct m (some r) :: j | .release _ m r :: j => rows j ++ [pack p pol m r]
  | .direct _ none :: j | .reserve _ _ _ :: j => rows j

theorem rowLaw (j : Diary n L Raw) :
    inputs (rows p pol j) = targets pol (MultiUser.entitled j) := by
  induction j with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | direct m r =>
      cases r
      · exact ih
      · unfold inputs targets at ih ⊢
        rw [rows,List.map_append,ih]; simp [MultiUser.entitled,record,pack]
    | reserve => exact ih
    | release =>
      unfold inputs targets at ih ⊢
      rw [rows,List.map_append,ih]; simp [MultiUser.entitled,pack]

theorem signed {m : Item L Raw} {r : Signature} (h : some r ∈ support (sign p x pol m)) :
    Logged p x pol (pack p pol m r).raw (pack p pol m r).input.1 (pack p pol m r) := by
  rw [sign,support_map] at h
  obtain ⟨d,_,hd⟩ := h
  have E := (exactRow p x pol m d).symm
  unfold coin at hd
  rw [hd] at E
  exact (exact_entry p x pol m.2.2 m.2.1 d (a:=pack p pol m r) E).2

theorem recorded {j : Diary n L Raw} (h : MultiUser.Proven (sign p x pol) j) :
    ∀ a ∈ rows p pol j, Logged p x pol a.raw a.input.1 a := by
  induction h with
  | start => simp [rows]
  | @direct j m r _ ok ih =>
    cases r
    · exact ih
    · intro a ha
      rw [rows,List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · exact ih a ha
      · exact signed p x pol ok
  | reserve _ _ ih => exact ih
  | release h prev ih =>
    intro a ha
    rw [rows,List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|rfl
    · exact ih a ha
    · exact signed p x pol (h.draw _ prev)

end DeviceBinding.SharpVec.WithPm.Mixed
