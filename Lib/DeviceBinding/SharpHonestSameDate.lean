-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestPairEncoding
import DeviceBinding.SharpHonestCommonClient

/-! Two ordinary signing calls for the same DATE value at two holder
points in PairTest.registration. The original scan has to choose the
right holder even when both raw values are identical. These deliberately
related bases serve only as an algebraic fixture. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Common (Holder Replies requests signedRow)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "pk₂" => (2 : BLSScalar) • b.g

def left : Holder ℕ := ⟨1,b.g,1⟩
def right : Holder ℕ := ⟨1,pk₂,2⟩

def client (_ : Parameters) := requests (left b) (right b)

theorem calls (p : Parameters) :
    IsQueryBoundP (client b p) (fun u => u.isRight = true) 2 :=
  Common.request_calls (left b) (right b)

variable (k : BLSScalarˣ)
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)

theorem admissible :
    Admissible (P) D (L) 1 b.g 1 1 ∧ Admissible (P) D (L) 1 (pk₂) 2 1 := by
  obtain ⟨a,c⟩ := Privacy.PairTest.both b (P) ((R).installed k)
  refine ⟨a,?_,a.encode,c.holder,c.point,?_,a.lower,a.upper⟩
  · change (Privacy.PairTest.policy b (P)).admits _ _ = _
    unfold Privacy.PairTest.policy
    split
    · rfl
    · exact decide_eq_true ⟨by decide,.inr rfl⟩
  · change (P).constantPoint + (2 : BLSScalar) • b.g +
      (1 : BLSScalar) • ((3 : BLSScalar) • b.g) ≠ 0
    by_cases h : (P).issuer = (Fixture.sharp b).issuer
    · rw [show (P).constantPoint = (2 : BLSScalar) • b.g from ite_eq_left h]
      refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (7 : BLSScalar) ≠ 0) b.nz)
      module
    · rw [show (P).constantPoint = (3 : BLSScalar) • b.g from ite_eq_right h]
      refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (8 : BLSScalar) ≠ 0) b.nz)
      module

/-- Selection depends only on the holder and signed value. The
additional universal clause is a scan fact, with no validity assertion
about any other signature at the same pair. -/
structure Selected (log : Log ℕ) (w : Credential) (a : Entry ℕ) : Prop where
  ready : Ready (P) D w k
  row : Keyed.Record (P) k (L) log w a
  raw : Keyed.Identified (P) (L) log w a
  same : ∀ u, Keyed.subject (P) u = Keyed.subject (P) w →
    Keyed.selectRow (P) log u = some a

theorem selected (log : Log ℕ) (w : Credential) (a : Entry ℕ)
    (ready : Ready (P) D w k) (rows : ∀ e ∈ log, Logged (P) k (L) e.raw e.input.1 e)
    (mem : a ∈ log) (key : a.input = Keyed.subject (P) w)
    (only : ∀ e ∈ log, e.input = a.input → e = a) : Selected b k log w a := by
  have scan : ∀ u, Keyed.subject (P) u = Keyed.subject (P) w →
      Keyed.selectRow (P) log u = some a := by
    intro u eq
    have old : Keyed.subject (P) u ∈ inputs log := List.mem_map.mpr ⟨a,mem,key.trans eq.symm⟩
    have someRow : Keyed.selectRow (P) log u ≠ none :=
      fun h => (Keyed.absent _ _ _).mp h old
    obtain ⟨e,he⟩ := Option.ne_none_iff_exists'.mp someRow
    have row := Keyed.selectRow_sound (P) k (L) log rows u he
    rw [only e row.member (row.key.trans (eq.trans key.symm))] at he
    exact he
  exact ⟨ready,Keyed.selectRow_sound (P) k (L) log rows w (scan w rfl),
    RawAt.matching_rows (P) k (L) w log ready.issued (Privacy.PairTest.policy_injective b _ _)
      rows mem key,scan⟩

structure Rows (a c : Entry ℕ) : Prop where
  first : a.input = (b.g,1)
  second : c.input = (pk₂,1)
  different : a.input.1 ≠ c.input.1
  same_value : a.input.2 = c.input.2
  first_raw : a.raw = 1
  second_raw : c.raw = 1
  first_record : Selected b k [a,c] (signedRow (left b) a) a
  second_record : Selected b k [a,c] (signedRow (right b) c) c

theorem records (e f : BLSScalar) {a c : Entry ℕ}
    (ha : issue (P) k (L) 1 b.g e = some a)
    (hc : issue (P) k (L) 1 (pk₂) f = some c) : Rows b k a c := by
  obtain ⟨l,r⟩ := admissible b k
  obtain ⟨ia,wa⟩ := ready_of_issue (P) D k (L) 1 b.g 1 1 ((R).setup k) l e ha
  obtain ⟨ic,wc⟩ := ready_of_issue (P) D k (L) 1 (pk₂) 2 1 ((R).setup k) r f hc
  have la := (exact_entry (P) k (L) 1 b.g e ha).2
  have lc := (exact_entry (P) k (L) 1 (pk₂) f hc).2
  have neq : a.input.1 ≠ c.input.1 := by
    rw [ia,ic]
    exact (Privacy.PairTest.distinct b (P)).2.2
  have rows : ∀ y ∈ [a,c], Logged (P) k (L) y.raw y.input.1 y := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · rw [la.2.2.1,ia]
      exact la
    · rw [lc.2.2.1,ic]
      exact lc
  refine ⟨ia,ic,neq,by rw [ia,ic],la.2.2.1,lc.2.2.1,?_,?_⟩
  · refine selected b k [a,c] _ a wa rows (by simp) ?_ ?_
    · exact Prod.ext ((congrArg Prod.fst ia).trans (one_smul (BLSScalar) b.g).symm) rfl
    · intro y hy eq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      exact hy.resolve_right (fun h => neq (congrArg Prod.fst (eq.symm.trans (congrArg Entry.input h))))
  · refine selected b k [a,c] _ c wc rows (by simp) ?_ ?_
    · have h : c.input.1 = pk₂ := congrArg Prod.fst ic
      exact Prod.ext h rfl
    · intro y hy eq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      exact hy.resolve_left (fun h => neq (congrArg Prod.fst ((congrArg Entry.input h.symm).trans eq)))

end DeviceBinding.SharpDate.Honest.Online.SameDate
