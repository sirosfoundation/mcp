-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelayAttribution
import Socket.Credential.TypedRelayKnowledge

/-! # Reusing earlier whole-presentation knowledge after actual signing

The replacement credential reader and the earlier whole-system reader
must cover the projections of this wallet. A compatible conversion
preserves the predicate checks and fixes all predicate-read messages.
The signature reduction uses the replacement issuer. No guarantee
about the earlier issuer is needed.
-/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay.Issued

open OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description) (k : Core d) (f : Convert d k)
variable (i : Issue.Issuer (install d k)) (p : Issue.Wallet (install d k) i)
    (a : PrefixView.CoreRules (install d k)) (b : PublicRules d) (α ε : ℝ≥0∞)
local notation "new" => (install d k)

/-- For supplied readers, charge the two actual projection errors and
the actual signature game of the joined reader. No choice of a reader
depending on the live issuer's private state or log is made. -/
theorem fromReaders (v : PrefixView.Exposure new i p)
    (r : Relay.Seeded new v.Seed) (localReader : Relay.Local new v.Seed)
    (oldReader : d.Reader (Relay.Tape d k r))
    (agree : Compatible d k f) (real : Realizes new r localReader)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    let c := PrefixView.client new i p v
    let e := PrefixView.reader new i p v (joined d k r oldReader)
    let err := (Relay.cd new).error (pure ()) (localProver new c) localReader +
      d.task.error (pure ()) (prior d k f c r) oldReader
    (Prod.fst <$> PrefixView.audit new i p e =ᵈ Issue.play new i p) ∧
    PrefixView.readerLoss new i p e ≤ err ∧
    Issue.win new i p ≤ PrefixView.failure new i p e ∧
    PrefixView.failure new i p e ≤ err + Issue.advantage new i p (PrefixView.core new i p e) ∧
    ∀ pk, IsQueryBoundP (Issue.forger new i p (PrefixView.core new i p e) pk)
      (fun u => u.isRight = true) s := by
  have bound := Relay.cost d k f (PrefixView.client new i p v) r oldReader agree localReader real
  exact ⟨PrefixView.marginal new i p _,
    (readerLoss_eq new i p v _).trans_le bound,PrefixView.noRecord new i p _,
    (attribution new i p v _).trans (add_le_add bound le_rfl),
    Issue.calls new i p _ s cap⟩

/-- The first comparison concerns a returned certificate. The second
compares plain unsupported acceptance to failure of that very reader on
the original successful log. The signing budget counts refused calls too. -/
theorem composition (v : PrefixView.Exposure new i p)
    (agree : Compatible d k f)
    (closed : Allowed d k f (PrefixView.client new i p v) a b)
    (core : (Relay.cd new).Knowledge (pure ()) a α)
    (old : d.task.Knowledge (pure ()) b ε)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : PrefixView.Reader new i p,
      (Prod.fst <$> PrefixView.audit new i p e =ᵈ Issue.play new i p) ∧
      PrefixView.readerLoss new i p e ≤ α + ε ∧
      Issue.win new i p ≤ PrefixView.failure new i p e ∧
      PrefixView.failure new i p e ≤
        α + ε + Issue.advantage new i p (PrefixView.core new i p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new i p (PrefixView.core new i p e) pk)
        (fun u => u.isRight = true) s := by
  obtain ⟨e,bound⟩ := Relay.recover d k f (PrefixView.client new i p v)
    a b α ε agree closed core old
  refine ⟨PrefixView.reader new i p v e,PrefixView.marginal new i p _,
    (readerLoss_eq new i p v e).trans_le bound,PrefixView.noRecord new i p _,
    (attribution new i p v e).trans (add_le_add bound le_rfl),
    Issue.calls new i p _ s cap⟩

/-- If signing ignores proof setup, the exposed tape is the public key,
the wallet's returned state and the nonce. The signing phase can still
be adaptive and stateful. Eligibility of the two projections is explicit. -/
theorem ordinary (early : Issue.Early new i p)
    (agree : Compatible d k f)
    (closed : Allowed d k f (PrefixView.client new i p (PrefixView.early new i p early)) a b)
    (core : (Relay.cd new).Knowledge (pure ()) a α)
    (old : d.task.Knowledge (pure ()) b ε)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : PrefixView.Reader new i p,
      (Prod.fst <$> PrefixView.audit new i p e =ᵈ Issue.play new i p) ∧
      PrefixView.readerLoss new i p e ≤ α + ε ∧
      Issue.win new i p ≤ PrefixView.failure new i p e ∧
      PrefixView.failure new i p e ≤
        α + ε + Issue.advantage new i p (PrefixView.core new i p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new i p (PrefixView.core new i p e) pk)
        (fun u => u.isRight = true) s :=
  composition d k f i p a b α ε (PrefixView.early new i p early)
    agree closed core old s cap

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay.Issued
