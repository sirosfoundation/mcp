-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReport

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
variable {L N D : ℕ} (d : DateRangePortConfig N) (pg : PedGens BlsG1)
  (s : DateRangePortStatement) (a b : SharpDate.DateProof)

/-- On a compatible pair, the native reader returns either the canonical
packed value and its own opening, or a tested relation on the generators. -/
theorem reader_cases (pair : (d.fs pg).TranscriptPair s a b) :
    (∃ z : BLSScalar × BLSScalar,
      d.extract pg s a b = .inl ([z], (z.1.val,z.2)) ∧ Opens pg s.commitment z ∧
        d.lo ≤ z.1.val ∧ z.1.val ≤ d.hi) ∨
    (∃ e : BLSScalar × BLSScalar, d.extract pg s a b = .inr e ∧
      e.1 ≠ 0 ∧ e.1 • pg.Y0 + e.2 • pg.Y1 = 0) := by
  have result := d.sound pg pair
  generalize d.extract pg s a b = r at result ⊢
  cases r with
  | inr e => exact .inr ⟨e, rfl, result⟩
  | inl t =>
    obtain ⟨ops,w⟩ := t
    obtain ⟨opens,rel⟩ := result
    have h := rel (by
      change (ops.map Prod.fst).length = 1
      rw [List.length_map]
      exact (List.Forall₂.length_eq opens).symm)
    change ops = [((↑w.1 : BLSScalar),w.2)] ∧ d.lo ≤ w.1 ∧ w.1 ≤ d.hi at h
    obtain ⟨rfl,lo,hi⟩ := h
    left
    refine ⟨(↑w.1,w.2), ?_, ?_, ?_, ?_⟩
    · simp [d.packed_val hi]
      rfl
    · cases opens with | cons hd _ => exact hd
    · change d.lo ≤ (↑w.1 : BLSScalar).val
      rwa [d.packed_val hi]
    · change (↑w.1 : BLSScalar).val ≤ d.hi
      rwa [d.packed_val hi]


variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (o : Packet L N D) (s : Siblings L N)
local notation "F" => front p n hash o.points o.disclosed
local notation "W" => read o.validity s.validity
local notation "V" => recovered p n hash o s

/-- On a successful reading the native DATE output uses the actual signed
value at the configured projection. A mismatch pays an explicit relation. -/
theorem report_checked (x : BLSScalar) (words : Replay.Words)
    (ok : Replay.Accepted p n hash x (o,words))
    (pairs : Native p n hash o s) (nonzero : p.bases.pg.Y1 ≠ 0) :
    Checked p n hash o s x (report p n hash o s) := by
  obtain ⟨key,gate⟩ := accepted_key p n hash o (Replay.oracle (o,words)) x ok
  have hc := (installation p n hash o s (Replay.oracle (o,words)) x ok pairs).2.1
  unfold report
  cases ec : core p n hash o s with
  | inr e =>
    rw [ec] at hc
    change p.bases.tests p.issuer e
    rw [key]
    exact hc
  | inl v =>
    have ev : v = vector (F).statement o.validity s.validity o.holder s.holder := by
      unfold core reader at ec
      split at ec
      · contradiction
      · split at ec
        · contradiction
        · exact (Sum.inl.inj ec).symm
    subst v
    rw [ec] at hc
    obtain ⟨_,_,shown,opened⟩ := (represents (F).statement _).mp
      (pair_represents _ _ _ pairs.validity)
    obtain ⟨tag,factor,sig⟩ := hc.2.2.2
    have issued : Issued p.bases (V) x := ⟨tag,factor,sig⟩
    have opens : Opens p.bases.pg (F).dateView.commitment
        (Honest.selected p (V).value,W.2.2.2.2.2 p.date.position) :=
      (pair_projections _ _ _ pairs.validity).2 p.date.position
    rcases reader_cases p.date p.bases.pg (F).dateView o.date s.date pairs.datePair with
      ⟨z,h,op,lo,hi⟩ | ⟨e,h,test⟩
    · rw [h]
      change Checked p n hash o s x (compareOpenings p (V) W.2.2.2.2.2 z)
      unfold compareOpenings
      dsimp only
      split
      next same =>
        subst z
        exact ⟨rfl,rfl,issued,shown,opened,h,lo,hi⟩
      next diff =>
        have ne := Credential.Frame.different_messages nonzero opens op diff
        exact ⟨sub_ne_zero.mpr ne, (pedRel_of_opens opens op diff).2⟩
    · rw [h]
      exact test

end DeviceBinding.SharpVec.Keyed
