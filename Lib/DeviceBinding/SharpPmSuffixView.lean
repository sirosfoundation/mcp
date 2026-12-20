-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmReport
import DeviceBinding.PmLastPrior
import Socket.Credential.FamilyPaidView

/-! Preserve honest stops by applying the same public success factor
when the earlier packet is absent. No PM query is made on this branch. -/
namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

local notation "ny" => (nym p pm w)
local notation "E" => (display p n hash pm cyclic w σ τ)
variable (x : BLSScalar)

open Socket.Credential
open SharpDate.Privacy (Alphabet.price)
variable (before after : Finset FieldWord)
local notation "seen" => (Privacy.revealed p w)
local notation "old" => (Privacy.withFront p n hash cyclic w σ)

noncomputable def suffixTry (name : BlsG1) (y : Y) : ProbComp (Option Z) :=
  if y.2.1.isSome then
    Option.map (Prod.mk y) <$> Last.attempt pm G (nativeAt n pm name y.1) τ after
  else Screen.priced after (y,none,τ)

theorem suffix_exact (ok : Valid p pm w x) (cover : Last.Covers τ after)
    (y : Y) (hy : y ∈ support old) :
    Screen.Paid (append n pm τ ny (common p pm τ) y)
      (suffixTry p n pm τ after ny y) (Screen.price after) := by
  simp only [Privacy.withFront,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hy
  obtain ⟨t,_,a,_,rfl⟩ := hy
  have hw := witness p n hash pm w t ok
  let s := nativeAt n pm ny (prepared p n hash w t)
  have ex : ∃ u, Pseudonym.ValidWitness G (pm.native s) u := ⟨_,hw⟩
  unfold suffixTry append next
  split
  · have H := Screen.priced_exact (Last.real pm G s τ ex.choose) after _
      (Last.attempt_law pm G s τ ex.choose after ex.choose_spec cover)
    have e : common p pm τ s = Last.real pm G s τ ex.choose := by
      rw [common,dite_eq_left ex]
    have K := Screen.map _ _ _ (Prod.mk (prepared p n hash w t,a)) H
    rw [← e] at K
    exact K
  · exact Screen.priced_exact _ after _ (by rw [pure_bind])

end DeviceBinding.SharpVec.WithPm.Show
