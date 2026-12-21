-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Batch
import DeviceBinding.SharpMixRecords

/-! The holder scalar is sampled at registration. A later vector can depend
on the point. Only successful fresh reservations add to the live roster. -/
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

variable (owner : Fin n → Fin h) (t : Memory n h S) (u : Fin h) (x : BLSScalarˣ)
    (hear : S → Reply L N D k n → S)

def insertKey (b : Accounts n h) (u : Fin h) (x : BLSScalarˣ) :=
  {b with keys := Function.update b.keys u (some x)}

theorem registration (free : t.accounts.keys u = none) :
    let b := insertKey t.accounts u x
    let pt := x.val • p.bases.holderBase
    let staged : Memory n h S := ⟨t.publicState,b,.publish pt⟩
    (.skip,staged) ∈ support (prepare p pm pol owner t (.register u)) ∧
    receive p pm pol hear staged .skipped = ⟨hear t.publicState (.point pt),b,.idle⟩ := by
  refine ⟨?_,rfl⟩
  rw [prepare, free]
  simp only [mem_support_bind_iff]
  exact ⟨x,by simp,by simp [insertKey]⟩

theorem same_key (i : Fin n) (m : Fin L → Raw) (own : owner i = u)
    (live : t.accounts.released u = none) (key : t.accounts.keys u = some x) :
    prepare p pm pol owner t (.reserve i m) =
      pure (.reserve i (x.val,x.val • p.bases.holderBase,m),{t with job := .enrolling i}) := by
  simp [prepare,available,own,key,live]

theorem closed (i : Fin n) (m : Fin L → Raw) (own : owner i = u)
    (rs : Bundle n) (used : t.accounts.released u = some rs) :
    prepare p pm pol owner t (.reserve i m) = pure (.skip,{t with job := .deny}) := by
  simp [prepare,available,own,used]

theorem reserve_result (i : Fin n) (r : Bool) (j : Fin n) :
    (receive p pm pol hear {t with job := .enrolling i} (.registered r)).accounts.enrolled j =
      ((i == j && r) || t.accounts.enrolled j) := by
  cases r <;> by_cases e : j = i <;> simp [e,receive,respond,Function.update,Ne.symm]

omit [DecidableEq (Address L N D)] in
theorem entitlements (a b : Item L Raw) (r s : Signature) (i j : Fin n) (d : Diary n L Raw)
    (reply : Option Signature) :
    rows p pol (.release j b s :: .release i a r :: d) =
      rows p pol d ++ [Mixed.pack p pol a r,Mixed.pack p pol b s] ∧
    rows p pol (.reserve i a reply :: .direct b none :: d) = rows p pol d ∧
    MultiUser.entitled (.release j b s :: .release i a r :: .reserve i a reply :: d) =
      b :: a :: MultiUser.entitled d := by
  simp [rows,MultiUser.entitled]

end DeviceBinding.SharpVec.WithPm.Mixed.Group
