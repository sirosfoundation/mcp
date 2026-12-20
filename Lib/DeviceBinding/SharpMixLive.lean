-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixPort
import Socket.Credential.MultiLive

/-! One credential per live slot. The one-pass display includes the observable stops and all previously occupied cells. -/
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

variable [DecidableEq (Address L N D)]
open Socket.Credential.Exposure (serve)
noncomputable def live (m : Item L Raw) (r : Option Signature) :=
  Exposure.actual p hash pm cyclic x
    (Honest.credential m.1 (m.2.1,pol.encode ∘ m.2.2) (r.getD (0,0)))

noncomputable def sim (m : Item L Raw) (i : PluginNonce) (t : Exposure.Tbl L N D) :=
  OnePass.simulate p i hash pm cyclic t (pol.encode ∘ m.2.2 ∘ p.layout.rev)
    (polynomial p pm (pol.encode ∘ m.2.2))

theorem single (setup : Setup p x) (m : Item L Raw) (h : True ∧ allowed p pm pol m)
    (r : Option Signature) (hr : r ∈ support (sign p x pol m)) (ne : r ≠ none)
    (i : PluginNonce) (t : Exposure.Tbl L N D) (b : ℕ) (small : CacheSize t b) :
    Session.tv (live p hash pm cyclic x pol m r i t) (sim p hash pm cyclic pol m i t) ≤
      (b : ℝ≥0∞) / blsOrder := by
  obtain ⟨r,rfl⟩ := Option.ne_none_iff_exists'.mp ne
  rw [sign,support_map] at hr
  obtain ⟨d,_,hd⟩ := hr
  have E := (exactRow p x pol m d).symm
  change reply p x pol (m.2,d) = some r at hd
  rw [hd] at E
  obtain ⟨_,ready⟩ := ready_of_issue p x pol m.2.2 m.2.1 m.1 setup h.2.1 d (a:=pack p pol m r) E
  have act := h.2.2
  exact OnePass.single p i hash pm cyclic (Honest.credential m.1 (pack p pol m r).input r) t x
    ⟨ready,act.allowed,act.count,act.op,act.bp,act.nz,act.diff⟩ b small

noncomputable def world (setup : Setup p x) : Port.World (channel p pm pol) :=
  model (sign p x pol) (live p hash pm cyclic x pol) (sim p hash pm cyclic pol) 4 blsOrder
    (fun _ _ _ _ _ => Exposure.growth p hash pm cyclic x _)
    (single p hash pm cyclic x pol setup)

end DeviceBinding.SharpVec.WithPm.Mixed
