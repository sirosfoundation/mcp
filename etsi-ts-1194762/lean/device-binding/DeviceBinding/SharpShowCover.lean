-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmPrior
import DeviceBinding.SharpPmRecovery
import DeviceBinding.SharpPmOne
import Socket.Credential.HeldReport

/-! The public cover is a set of earlier replies, obtained from the state of
the logical oracle. No hidden record or future draw is used. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Classical in
noncomputable def book {H : Type} (t : Cache H FieldWord) : Finset FieldWord :=
  Finset.univ.filter fun v => ∃ j, t j = some v

theorem saved {H : Type} (t : Cache H FieldWord) (j : H) (v : FieldWord)
    (h : t j = some v) : v ∈ book t := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,h⟩

theorem card {H : Type} (t : Cache H FieldWord) (n : ℕ) (sz : CacheSize t n) :
    (book t).card ≤ n := by
  classical
  obtain ⟨l,len,cov⟩ := sz
  suffices sub : book t ⊆ (l.map (fun j => (t j).getD 0)).toFinset from
    (Finset.card_le_card sub).trans
      ((List.toFinset_card_le _).trans (by simpa using len))
  intro v hv
  obtain ⟨j,h⟩ := (Finset.mem_filter.mp hv).2
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,cov j (by simp [h]),by simp [h]⟩)

end DeviceBinding.SharpVec.WithPm.Exposure
