-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeSingle
import DeviceBinding.SharpMergeClient

/-! One authentic enrollment draw, followed by adaptive requests. The proof pays for oracle contact on the actual table before each new preparation. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Exposure (Steps Tbl)
open Honest.Online
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]
variable (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
    (m : Fin L → Raw) (pk : BlsG1) (h : BLSScalar)
    {S : Type} (a : Steps L N D k S) (notify : S → Bool → S) (s : S) (t : Tbl L N D)

open Socket.Credential.Exposure (serve continuation liftCall)
local notation "v" => (pol.encode ∘ m)
local notation "pub" => resume p hash pm cyclic a notify (v ∘ p.layout.rev) (polynomial p pm v)
variable (setup : Setup p x) (ok : Admissible p pol m pk h)
include setup ok in
theorem comparison (extra : Extra p pm (pol.encode ∘ m)) (n : ℕ)
    (small : CacheSize t n) :
    Session.tv (Prod.snd <$> Exposure.enroll p hash pm cyclic x pol m pk h a notify s t)
      (pub s t) ≤ price a n := by
  refine continuation _ _ (Exposure.held (Raw:=Raw) p hash pm cyclic x h) _ a notify s t _
    (Exposure.publicRefusal p x pol m pk h setup ok) _ _ _ small
    (fun _ _ _ => Exposure.growth _ _ _ _ _ _) ?_
  intro d r hr
  obtain ⟨eq,ready⟩ := ready_of_issue p x pol m pk h setup ok d hr
  have act : Extra p pm r.input.2 := by rw [eq]; exact extra
  let w := Honest.credential h r.input r.reply
  have valid : Valid p pm w x := ⟨ready,act.allowed,act.count,act.op,act.bp,act.nz,act.diff⟩
  apply liftCall
  intro i u j sizeU
  have first : Privacy.revealed p w = (pol.encode ∘ m) ∘ p.layout.rev := by
    unfold w; rw [eq]; rfl
  have second : nym p pm w = polynomial p pm (pol.encode ∘ m) := by
    unfold w; rw [eq]; rfl
  have cmp := single p i hash pm cyclic w u x valid j sizeU
  rwa [first,second] at cmp

end DeviceBinding.SharpVec.WithPm.OnePass
