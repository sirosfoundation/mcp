-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecCommon
import DeviceBinding.SharpVecExplains

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest Honest.Online
variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (x : BLSScalar) (policy : Policy L Raw)
    (i j : Holder L Raw) (a b : Entry L Raw) (side : Bool)

def chosen : Credential L := choose (signedRow i a) (signedRow j b) side

/-- Select on the holder point and *all* encoded messages.
The second credential can be presented while the first row is returned. -/
def firstRow : Entry L Raw :=
  if a.input = (if side then b.input else a.input) then a else b

theorem firstRow_selected (diff : a.input ≠ b.input) :
    firstRow a b side = if side then b else a := by
  cases side <;> simp [firstRow,diff]

theorem firstRow_duplicate (same : a.input = b.input) :
    firstRow a b side = a := by
  cases side <;> simp [firstRow,same]

theorem firstRecord (left : Cleared p policy i) (right : Cleared p policy j)
    (ha : Logged p x policy i.raw i.point a) (hb : Logged p x policy j.raw j.point b) :
    Keyed.Record p x policy [a,b] (chosen i j a b side) (firstRow a b side) := by
  have logged : ∀ z ∈ [a,b], Logged p x policy z.raw z.input.1 z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [ha.2.2.1,ha.2.2.2.2.2.1]
      exact ha
    · rw [List.mem_singleton.mp hz,hb.2.2.1,hb.2.2.2.2.2.1]
      exact hb
  apply Keyed.selectRow_sound p x policy _ logged
  have subject : Keyed.subject p (chosen i j a b side) =
      (if side then b.input else a.input) := by
    cases side
    · exact Prod.ext (left.point.symm.trans ha.2.2.2.2.2.1.symm) rfl
    · exact Prod.ext (right.point.symm.trans hb.2.2.2.2.2.1.symm) rfl
  unfold Keyed.selectRow Credential.HolderScan.scan
  rw [subject]
  cases side
  · simp [firstRow]
  · by_cases eq : a.input = b.input
    · simp [firstRow,eq]
    · have h : ¬ (a.input.1 = b.input.1 ∧ a.input.2 = b.input.2) :=
        fun e => eq (Prod.ext e.1 e.2)
      simp [firstRow,eq,h]

def FirstMatch (rho : Fin N → BLSScalar) (r : Replay.Saved L N D) : Prop :=
  ∃ s, r.2 = some s ∧ Native p n hash r.1.1 s ∧
    Keyed.submit p n hash r = some (.credential (chosen i j a b side) rho) ∧
    Keyed.Valid p n hash r.1.1 s x (chosen i j a b side) rho ∧
    Keyed.Record p x policy [a,b] (chosen i j a b side) (firstRow a b side)

theorem first_framed (rho : Fin N → BLSScalar) (r : Replay.Saved L N D)
    (ok : Replay.Accepted p n hash x r.1) (hit : FirstMatch p n hash x policy i j a b side rho r) :
    Keyed.Framed p n hash x policy [a,b] r := by
  obtain ⟨s,h,na,out,v,rec⟩ := hit
  exact Keyed.delivered_frame p n hash x policy _ _ ok ⟨s,_,_,_,h,na,out,v,rec⟩

end DeviceBinding.SharpVec.Honest.Online.Common
