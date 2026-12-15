-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IssuedProjection

/-! # Same-record recovery from individual challenges in the issuance game

The original experiment includes the sampled issuer, raw issuance log,
nonce, public setup and the wallet state producing a selected statement.
Success explains one admitted record, its exact raw disclosures, the
entire encoded vector and every module at the original commitments.

The local hypotheses include the signing access in challenged.
No runtime or live device-signing guarantee is part of this statement. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance.Shared

open OracleComp OracleSpec ENNReal Independent

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G Raw Context T State A B Nonce Claim : Type}
  {L N P : ℕ} {S Y : Fin (P+1) → Type} {I : Scheme F L}
  (d : Layout F R U G Raw I.Public I.Auth Context Nonce Claim L N S Y)
  (c : Commitment F R U G) (j : Machine I A B State)
  (b : Wallet Raw A B U I.Public T G Nonce Claim L N S Y)

local notation "Input" => Data I.Public U T Nonce S
local notation "Base" => I.Key × List (Record Raw L) × Input

variable {Z : Fin (P+1) → Type} (k : Ceremony U S Z)
local notation "Draw" => Parameters S × Parameters Z
local notation "Call" => (I.Key × T × List (Record Raw L)) × Nonce

variable (e : TapeReaders d T Z)

variable [DecidableEq F]

/-- A binding challenger supplies u. This client simulates the issuer,
the successful log, wallet, and reconstruction itself. -/
noncomputable def binding (u : U) : ProbComp (Option (OpeningPair F R)) := do
  let s ← packages (d.params u)
  let y ← issued d j b u s
  let x := row I u s y
  let v ← k.reconstruct u s
  compareOpenings (active d b x.2.2) <$> packages (useTape d b k e x.2.2 v)

noncomputable def bindingWin :=
  Pr{let z ← Session.Visible.showWith c.setup (binding d j b k e)}[Win c z.1 z.2]

theorem binding_eq :
    reports d b <$> recorded d c j b k e =
      Session.Visible.showWith c.setup (binding d j b k e) := by
  rw [recorded,original_issued]
  simp only [Session.Visible.showWith,binding,after,bind_assoc,bind_map_left,
    map_bind,Functor.map_map]
  rfl

variable [DecidableEq Raw]

noncomputable def reductions :=
  issuerAdvantage d c j b (single d b k e 0) +
    (encodingAdvantage d c j b (single d b k e 0) + bindingWin d c j b k e)

noncomputable def allowance :=
  (∑ i, challengeError d c j b k i (e i)) + k.fee c.setup + reductions d c j b k e

theorem missed_le (h : d.params = k.params) :
    Pr{let z ← recorded d c j b k e}[accepts d b z.1.2.2 ∧ ¬ Certified d c b z] ≤
      allowance d c j b k e := by
  have H := attributable d c j b (single d b k e 0) (recorded d c j b k e)
    (retained d c j b k e) (score d c j b k e 0)
  rw [binding_eq] at H
  exact H.trans (add_le_add (errors d c j b k e h) le_rfl)

theorem no_record_le (h : d.params = k.params) :
    Pr{let z ← original d c j b}[accepts d b z.2.2 ∧ ¬ Satisfies d c b z] ≤
      allowance d c j b k e := by
  rw [← (retained d c j b k e).prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (fun z hz =>
    ⟨hz.1,fun ok => hz.2 (certified_satisfies d c b z ok)⟩)).trans
      (missed_le d c j b k e h)

/-- The issuer forger uses the public signing interface, and samples
a reconstructed tape without accessing the other readers' results.
The same shared statistical term pays for all projections. -/
theorem oneRecord (h : d.params = k.params) :
    (Sigma.fst <$> recorded d c j b k e =ᵈ original d c j b) ∧
    Pr{let z ← recorded d c j b k e}[accepts d b z.1.2.2 ∧ ¬ Certified d c b z] ≤
      allowance d c j b k e ∧
    Pr{let z ← original d c j b}[accepts d b z.2.2 ∧ ¬ Satisfies d c b z] ≤
      allowance d c j b k e ∧
    ∀ q : ℕ, (∀ pk s, IsQueryBoundP (b.before pk s) (fun t => t.isRight = true) q) →
      ∀ pk, IsQueryBoundP (issuerClient d c b (single d b k e 0) pk)
        (fun t => t.isRight = true) q :=
  ⟨retained d c j b k e,missed_le d c j b k e h,no_record_le d c j b k e h,
    issuer_calls d c b (single d b k e 0)⟩

theorem selectedReaders (h : d.params = k.params)
    (ε : Fin (P+1) → ℝ≥0∞)
    (each : ∀ i, ∃ E : TapeReader d T Z i, challengeError d c j b k i E ≤ ε i) :
    ∃ r : TapeReaders d T Z,
      (Sigma.fst <$> recorded d c j b k r =ᵈ original d c j b) ∧
      Pr{let z ← recorded d c j b k r}[accepts d b z.1.2.2 ∧ ¬ Certified d c b z] ≤
        (∑ i, ε i) + k.fee c.setup + reductions d c j b k r := by
  choose r ok using each
  exact ⟨r,retained d c j b k r,(missed_le d c j b k r h).trans
    (add_le_add (add_le_add (Finset.sum_le_sum (fun i _ => ok i)) le_rfl) le_rfl)⟩

end Socket.Credential.Disclosure.Abstract.Issuance.Shared
