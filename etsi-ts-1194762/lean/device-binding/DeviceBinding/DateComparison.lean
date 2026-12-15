-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSDatePorts

/-! # The common DATE input, challenge and verifier in two typed games

Equality of the projection is conditional on the packet fields seen by
DATE. The two core challenges have different address spaces. The lemma
does not identify their joint distributions or their security games.
-/

namespace DeviceBinding.DateComparison
open AcceptedTranscript Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {L N D : ℕ} {Msg : Type} (b : BbsDate.Config L N Msg) (p : PSDate.Config L N D Msg)
  (x : BbsDate.Packet L N Msg) (y : PSDate.Packet L N D Msg)

structure SameConfig : Prop where
  pedersen : b.pg = p.pg
  date : b.date = p.date
  pos : b.indexes = p.pos
  encode : b.encode = p.encode

structure SameFields : Prop where
  points : x.statement.fields.commitments = y.commitments
  nonce : octets x.statement.nonce.val = y.nonce.val
  digest : x.digest = y.digest
  proof : x.dateProof = y.dateProof

theorem coordinate (cfg : SameConfig b p) (m : Fin L → Msg) :
    b.indexes b.date.position = p.pos p.date.position ∧
    b.encode (m (b.indexes b.date.position)) = p.encode (m (p.pos p.date.position)) := by
  rw [cfg.pos,cfg.date,cfg.encode]
  exact ⟨rfl,rfl⟩

theorem sameView (cfg : SameConfig b p) (fields : SameFields x y) :
    b.dateView x = p.dateView y := by
  unfold BbsDate.Config.dateView PSDate.Config.dateView
  congr 1
  · rw [fields.points,cfg.date]
  · exact fields.digest
  · exact Subtype.ext fields.nonce

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (a c : Fin 2 → FieldWord)
local notation "B" => BbsDate.setting (b.ports e) b.check
local notation "P" => p.setting e

theorem challenge (cfg : SameConfig b p) (fields : SameFields x y) :
    ∃ payload : ByteArray,
      (B).hashOf 1 (x,a) = (1,payload) ∧ (P).hashOf 1 (y,c) = .inr payload := by
  let body (d : DateRangePortConfig N) pg v proof :=
    d.payload v ((d.fs pg).firstMsg v proof)
  refine ⟨body b.date b.pg (b.dateView x) x.dateProof,rfl,?_⟩
  apply congrArg Sum.inr
  change body p.date p.pg (p.dateView y) y.dateProof = _
  rw [cfg.date,cfg.pedersen,sameView b p x y cfg fields,fields.proof]

theorem verifier (cfg : SameConfig b p) (fields : SameFields x y) (same : a 1 = c 1)
    (reply : FieldWord) :
    ((B).fs 1).accepts ((B).stmt 1 (x,a)) ((B).proof 1 (x,a)) reply =
    ((P).fs 1).accepts ((P).stmt 1 (y,c)) ((P).proof 1 (y,c)) reply := by
  change (compactScalarWordFS (b.date.fs b.pg)).accepts (b.dateView x) (x.dateProof,a 1) reply =
    (compactScalarWordFS (p.date.fs p.pg)).accepts (p.dateView y) (y.dateProof,c 1) reply
  rw [cfg.date,cfg.pedersen,sameView b p x y cfg fields,fields.proof,same]

theorem reader (cfg : SameConfig b p) (fields : SameFields x y)
    (sibling : Agm.Range.Proof BLSScalar BlsG1) :
    (b.plugin e).extract (b.dateView x) x.dateProof sibling =
    p.plugin.extract (p.dateView y) y.dateProof sibling := by
  change b.date.extract b.pg (b.dateView x) x.dateProof sibling =
    p.date.extract p.pg (p.dateView y) y.dateProof sibling
  rw [cfg.date,cfg.pedersen,sameView b p x y cfg fields,fields.proof]

end DeviceBinding.DateComparison
