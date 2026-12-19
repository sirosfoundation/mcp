-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmVerifier
import DeviceBinding.DatePmComparison
import DeviceBinding.DatePmDisjoint
import DeviceBinding.DatePmMembers

/-! Transport of the actual native readers. A new issuer may recompute a
different digest. The equality here only applies on equal local inputs. -/

namespace DeviceBinding.DatePm.Three
open Socket Star AcceptedTranscript SharpVec.WithPm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : PSDatePm.Config L N D k BLSScalar)
    (gens : Socket.Credential.SharpVec.Bases BlsG1 L)
    (issuer : BlsG1) (domain : Octets)

/-- Copy the public layout. Supply all keyed bases independently of
the earlier credential. Only the Pedersen generators must agree. -/
def keyed : SharpVec.Config L N D where
  bases := {gens with pg := p.pg}
  issuer := issuer
  domain := domain
  date := p.date
  layout := ⟨p.pos,p.unique,p.rev,p.distinct,p.disjoint⟩

local notation "K" => (keyed p gens issuer domain)
variable (b : BbsDatePm.Config L N k BLSScalar)
    (x : BbsDatePm.Packet L N k BLSScalar) (y : PSDatePm.Packet L N D k BLSScalar)
    (n : PluginNonce) (hash : SharpVec.Digest L N D)
    (z : Submission L N D k)

theorem ordered (cfg : SameConfig b p) :
    b.indexes b.date.position = (K).layout.pos (K).date.position ∧
    b.indexes ∘ b.pm.positions = (K).layout.pos ∘ p.pm.positions ∧
    p.rev = (K).layout.rev := by
  rw [cfg.pos,cfg.date,cfg.pm]
  exact ⟨rfl,rfl,rfl⟩

structure Same : Prop where
  first : SameFields x y
  points : y.commitments = z.packet.points.commitments
  nonce : y.nonce = n
  digest : y.digest = hash K n z.packet.disclosed z.packet.points.commitments
  date : y.dateProof = z.packet.date
  nym : y.nym = z.nym
  pm : y.pmProof = z.proof

local notation "Q" => (input K n hash z)

theorem projected (h : Same p gens issuer domain x y n hash z) :
    p.dateView y = (Q).date (K).date ∧ p.pmView y = (Q).pm p.pm := by
  constructor
  · change DateRangePortStatement.mk (y.commitments p.date.position) y.digest y.nonce = _
    rw [h.points,h.digest,h.nonce]
    rfl
  · unfold PSDatePm.Config.pmView
    rw [h.points,h.nym,h.digest,h.nonce]
    rfl

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

theorem originalReaders (cfg : SameConfig b p) (h : Same p gens issuer domain x y n hash z)
    (d : Date) (u : Nym k) :
    (b.plugins e 0).extract (b.dateView x) x.dateProof d =
        (p.plugins 0).extract (p.dateView y) y.dateProof d ∧
    (b.plugins e 1).extract (b.pmView x) x.pmProof u =
        (p.plugins 1).extract (p.pmView y) y.pmProof u ∧
    (p.plugins 0).extract (p.dateView y) y.dateProof d =
        (family K n hash p.pm).read z (d,u) 0 ∧
    (p.plugins 1).extract (p.pmView y) y.pmProof u =
        (family K n hash p.pm).read z (d,u) 1 := by
  obtain ⟨a,c⟩ := DatePm.readers b p x y e cfg h.first d u
  obtain ⟨dv,pv⟩ := projected p gens issuer domain x y n hash z h
  refine ⟨a,c,?_,?_⟩
  · change p.date.extract p.pg (p.dateView y) y.dateProof d =
      p.date.extract p.pg ((Q).date (K).date) z.packet.date d
    rw [dv,h.date]
  · change p.pm.extract (p.pmView y) y.pmProof u =
      p.pm.extract ((Q).pm p.pm) z.proof u
    rw [pv,h.pm]

end DeviceBinding.DatePm.Three
