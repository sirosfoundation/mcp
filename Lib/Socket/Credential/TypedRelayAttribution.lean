-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelayGame

/-! # Charging the chosen-packet recovery loss in the live issuance game

The public part of the honest issuer experiment includes the state returned
by the pre-nonce wallet. An Exposure reconstructs the prover tape from that
state, the public key, the public setup and the nonce. The signing log and
the issuer secret stay with the challenger. We retain all attempts.
-/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay.Issued

open OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description) (i : Issue.Issuer d) (p : Issue.Wallet d i)

/-- The successful log records message vectors. Its matching entry need
not have returned the particular authenticator found by the reader. -/
theorem recorded_iff (z : PrefixView.Audit d i p) :
    PrefixView.recorded d i p z ↔
      ∃ w, z.2 = some w ∧
        valid d z.1.1 (((Issue.sent d i p z.1).1,Issue.key d i p z.1),(Issue.sent d i p z.1).2) w ∧
        w.1 ∈ z.1.2.1.2.2 ∧ i.allows (Issue.key d i p z.1) w.1 = true ∧
        ∃ tape a, (i.sign z.1.2.1.1 tape w.1).1 = some a :=
  Iff.rfl

variable (v : PrefixView.Exposure d i p)

def release (z : Trial d v.Seed) : PrefixView.PublicTrial d i p :=
  (z.1,v.showAt z.1 z.2.1,z.2.2)

local notation "client" => (PrefixView.client d i p v)
variable (e : Reader d v.Seed)
local notation "reader" => (PrefixView.reader d i p v e)

theorem publicLaw :
    PrefixView.publicPart d i p <$> PrefixView.audit d i p reader =ᵈ
      release d i p v <$> audit d client e := by
  refine (PrefixView.public_trial d i p v e).trans ?_
  simp only [PrefixView.simulated,audit,map_bind,map_pure]
  rfl

/-- Both tests concern the packet verifier. The live acceptance event
also checks that the context carries the actual challenge nonce. -/
theorem miss_iff (z : Trial d v.Seed) :
    PrefixView.miss d i p (release d i p v z) ↔ missed d client z :=
  Iff.rfl

theorem readerLoss_eq :
    PrefixView.readerLoss d i p reader = fee d client e := by
  rw [PrefixView.readerLoss,← prEvent_map,(publicLaw d i p v e).prEvent_eq,prEvent_map]
  rfl

/-- Recovery on the same live run, including the actual openings, the
authentication, and all predicate witnesses for one admitted logged vector.
The extra term is the success probability of the derived signing client. -/
theorem attribution :
    PrefixView.failure d i p reader ≤
      fee d client e + Issue.advantage d i p (PrefixView.core d i p reader) := by
  rw [← readerLoss_eq d i p v e]
  exact PrefixView.loss d i p reader

/-- The weaker event concerns the existence of a record and has no reader
in its definition. Its bound uses the same forger as recovery. -/
theorem unforge :
    Issue.win d i p ≤ fee d client e + Issue.advantage d i p (PrefixView.core d i p reader) :=
  (PrefixView.noRecord d i p reader).trans (attribution d i p v e)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay.Issued
