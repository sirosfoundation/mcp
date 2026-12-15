-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmPorts
import DeviceBinding.PSDatePmPorts
import DeviceBinding.DatePmProjection
import DeviceBinding.DatePmOracle

/-! # Both native plugins after a change of credential core

The hypotheses identify shared parameters and fields, not verifier
answers, challenge inputs or extracted outputs. Distinct issuer key,
credential, proof and core-address types remain possible. -/

namespace DeviceBinding.DatePm
open AcceptedTranscript Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg : Type} (b : BbsDatePm.Config L N k Msg)
  (p : PSDatePm.Config L N D k Msg)
  (x : BbsDatePm.Packet L N k Msg) (y : PSDatePm.Packet L N D k Msg)

structure SameConfig : Prop where
  pedersen : b.pg = p.pg
  date : b.date = p.date
  pm : b.pm = p.pm
  pos : b.indexes = p.pos
  encode : b.encode = p.encode
  policy : b.admits = p.admits

structure SameFields : Prop where
  points : x.statement.fields.commitments = y.commitments
  nonce : octets x.statement.nonce.val = y.nonce.val
  digest : x.digest = y.digest
  dateProof : x.dateProof = y.dateProof
  nym : x.nym = y.nym
  pmProof : x.pmProof = y.pmProof

theorem coordinates (cfg : SameConfig b p) (m : Fin L → Msg) :
    (b.admits m ↔ p.admits m) ∧
    b.indexes b.date.position = p.pos p.date.position ∧
    b.encode (m (b.indexes b.date.position)) = p.encode (m (p.pos p.date.position)) ∧
    b.indexes ∘ b.pm.positions = p.pos ∘ p.pm.positions ∧
    b.encode ∘ m ∘ b.indexes ∘ b.pm.positions = p.encode ∘ m ∘ p.pos ∘ p.pm.positions := by
  rw [cfg.pos,cfg.date,cfg.encode,cfg.pm,cfg.policy]
  exact ⟨Iff.rfl,rfl,rfl,rfl,rfl⟩

theorem views (cfg : SameConfig b p) (h : SameFields x y) :
    b.dateView x = p.dateView y ∧ b.pmView x = p.pmView y := by
  have hn : (b.dateView x).nonce = y.nonce := Subtype.ext h.nonce
  constructor
  · change DateRangePortStatement.mk (x.statement.fields.commitments b.date.position)
        x.digest (b.dateView x).nonce =
      DateRangePortStatement.mk (y.commitments p.date.position) y.digest y.nonce
    rw [h.points,cfg.date,h.digest,hn]
  · unfold BbsDatePm.Config.pmView PSDatePm.Config.pmView
    rw [h.points,cfg.pm,h.nym,h.digest,hn]

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (a c : Fin 3 → FieldWord)
local notation "B" => BbsDatePm.setting (b.ports e) b.check
local notation "P" => p.setting e

theorem challenge (cfg : SameConfig b p) (h : SameFields x y) (i : Fin 2) :
    ∃ payload : ByteArray, (B).hashOf i.succ (x,a) = .inr (i,payload) ∧
      (P).hashOf i.succ (y,c) = .inr (i,payload) := by
  obtain ⟨dv,pv⟩ := views b p x y cfg h
  fin_cases i
  · let body (d : DateRangePortConfig N) pg v proof :=
      d.payload v ((d.fs pg).firstMsg v proof)
    refine ⟨body b.date b.pg (b.dateView x) x.dateProof,rfl,?_⟩
    change Sum.inr ((0 : Fin 2),body p.date p.pg (p.dateView y) y.dateProof) =
      Sum.inr ((0 : Fin 2),body b.date b.pg (b.dateView x) x.dateProof)
    rw [cfg.date,cfg.pedersen,dv,h.dateProof]
  · let body (d : PolynomialPseudonymPortConfig N k) pg v proof :=
      d.payload v ((d.fs pg).firstMsg v proof)
    refine ⟨body b.pm b.pg (b.pmView x) x.pmProof,rfl,?_⟩
    change Sum.inr ((1 : Fin 2),body p.pm p.pg (p.pmView y) y.pmProof) =
      Sum.inr ((1 : Fin 2),body b.pm b.pg (b.pmView x) x.pmProof)
    rw [cfg.pm,cfg.pedersen,pv,h.pmProof]

theorem verifier (cfg : SameConfig b p) (h : SameFields x y)
    (i : Fin 2) (same : a i.succ = c i.succ) (reply : FieldWord) :
    ((B).fs i.succ).accepts ((B).stmt i.succ (x,a)) ((B).proof i.succ (x,a)) reply =
    ((P).fs i.succ).accepts ((P).stmt i.succ (y,c)) ((P).proof i.succ (y,c)) reply := by
  obtain ⟨dv,pv⟩ := views b p x y cfg h
  fin_cases i
  · change (compactScalarWordFS (b.date.fs b.pg)).accepts (b.dateView x) (x.dateProof,a 1) reply =
      (compactScalarWordFS (p.date.fs p.pg)).accepts (p.dateView y) (y.dateProof,c 1) reply
    change a 1 = c 1 at same
    rw [cfg.date,cfg.pedersen,dv,h.dateProof,same]
  · change (compactScalarWordFS (b.pm.fs b.pg)).accepts (b.pmView x) (x.pmProof,a 2) reply =
      (compactScalarWordFS (p.pm.fs p.pg)).accepts (p.pmView y) (y.pmProof,c 2) reply
    change a 2 = c 2 at same
    rw [cfg.pm,cfg.pedersen,pv,h.pmProof,same]

theorem readers (cfg : SameConfig b p) (h : SameFields x y)
    (d : Agm.Range.Proof BLSScalar BlsG1) (u : Pseudonym.Proof BLSScalar k) :
    (b.plugins e 0).extract (b.dateView x) x.dateProof d =
        (p.plugins 0).extract (p.dateView y) y.dateProof d ∧
    (b.plugins e 1).extract (b.pmView x) x.pmProof u =
        (p.plugins 1).extract (p.pmView y) y.pmProof u := by
  obtain ⟨dv,pv⟩ := views b p x y cfg h
  constructor
  · change b.date.extract b.pg (b.dateView x) x.dateProof d =
      p.date.extract p.pg (p.dateView y) y.dateProof d
    rw [cfg.date,cfg.pedersen,dv,h.dateProof]
  · change b.pm.extract (b.pmView x) x.pmProof u =
      p.pm.extract (p.pmView y) y.pmProof u
    rw [cfg.pm,pv,h.pmProof]

end DeviceBinding.DatePm
