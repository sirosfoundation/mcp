-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RegisteredClients

/-! # Joint recovery and unforgeability with replaceable authentication

This experiment preserves the successful pre-nonce issuance log, the
issuer sample, verifier nonce, and public inputs and tape determining
the original output. On all accepted runs, including ones with a valid
existing record, bound failure to recover one such record and the
joint witnesses. Separately derive the no-record bound on the plain
experiment. No random-oracle, total-time or anonymous signing-history
conclusion is built into these conditional inequalities. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance

open OracleComp OracleSpec ENNReal Independent

variable {F R U G Raw Context T State A B Nonce Claim : Type}
  {L N P : ℕ} {S Y : Fin (P+1) → Type} {I : Scheme F L}
  (d : Layout F R U G Raw I.Public I.Auth Context Nonce Claim L N S Y)
  (c : Commitment F R U G) (j : Machine I A B State)
  (b : Wallet Raw A B U I.Public T G Nonce Claim L N S Y)
  (e : Readers d b)

local notation "Base" => I.Key × List (Record Raw L) × Data I.Public U T Nonce S

/-- A semantic criterion on the original experiment. It does not call
the readers or assume an explanation, even when the log is empty. -/
def Satisfies (z : Base) : Prop :=
  let v := z.2.2
  let out := b.after v
  let x := active d b v
  ∃ raw ∈ z.2.1, d.policy.allows v.1 raw = true ∧
    Reveals x d.policy (d.rules v.1 v.2.2.2 out.1) raw ∧
    ∃ w : x.Witness, w.messages = d.policy.code raw ∧ x.Valid v.1 w ∧
      ∃ r, out.2.1 = view x c v.2.1.1 w r

variable [DecidableEq F]

def Certified (z : Full d b) : Prop :=
  let v := z.1.2.2
  let out := b.after v
  Explained (active d b v) c d.policy (d.rules v.1 v.2.2.2 out.1)
    v.2.1.1 v.1 out.2.1 z.1.2.1 z.2

theorem certified_satisfies (z : Full d b) (h : Certified d c b z) :
    Satisfies d c b z.1 := by
  obtain ⟨m,mem,_,a,r,w,t,_,eq,valid,opens,_⟩ := h
  exact ⟨m,mem,a,r,w,eq,valid,t,opens⟩

variable [DecidableEq Raw]

noncomputable def loss : ℝ≥0∞ :=
  (∑ i, localError d c j b i (e i)) +
    (issuerAdvantage d c j b (e 0) +
      (encodingAdvantage d c j b (e 0) + bindingAdvantage d c j b e))

theorem accepted_explained :
    Pr{let z ← joint d c j b e}[
      accepts d b z.1.2.2 ∧ ¬ Certified d c b z] ≤ loss d c j b e := by
  rw [loss,issuer_win d c j b e,encodingAdvantage,(encoding_law d c j b e).prEvent_eq,
    prEvent_map,bindingAdvantage,binding_law d c j b e,prEvent_map]
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add (errors d c j b e)
      ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))))
  rintro ⟨z,r⟩ hz ⟨pass,missing⟩
  have reached : z ∈ support (original d c j b) := by
    rw [← support_eq_of_evalDistEq (retained d c j b e),support_map]
    exact ⟨_,hz,rfl⟩
  obtain ⟨key,log⟩ := origin d c j b reached
  let v := z.2.2
  let out := b.after v
  let x := active d b v
  let rules := d.rules v.1 v.2.2.2 out.1
  by_cases good : ∀ i, Guarded x c d.policy rules v.2.1.1 v.1 out.2.1 i (r i)
  · have cases := attribution x c d.policy rules v.2.1.1 v.1 out.2.1 z.2.1 r
      (fun m h => (log m h).1) good
    right
    rcases cases.resolve_left missing with forge | other
    · left
      obtain ⟨m,w,eq,valid,fresh⟩ := forge
      refine ⟨m,w,eq,?_,fresh⟩
      change (d.request v.1 v.2.2.2 out.1).verify v.1 m w at valid
      rw [d.authFixed] at valid
      have pk : v.1 = I.pk z.1 := key
      rw [pk] at valid
      exact valid
    · exact .inr other
  · push Not at good
    obtain ⟨i,bad⟩ := good
    exact .inl ⟨i,pass i,bad⟩

theorem unforgeability :
    Pr{let z ← original d c j b}[
      accepts d b z.2.2 ∧ ¬ Satisfies d c b z] ≤ loss d c j b e := by
  rw [← (retained d c j b e).prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun ok => h.2 (certified_satisfies d c b z ok)⟩)).trans
      (accepted_explained d c j b e)

theorem oneIssuance :
    (Sigma.fst <$> joint d c j b e =ᵈ original d c j b) ∧
    Pr{let z ← joint d c j b e}[
      accepts d b z.1.2.2 ∧ ¬ Certified d c b z] ≤ loss d c j b e ∧
    Pr{let z ← original d c j b}[
      accepts d b z.2.2 ∧ ¬ Satisfies d c b z] ≤ loss d c j b e ∧
    ∀ q : ℕ, (∀ pk s, IsQueryBoundP (b.before pk s) (fun t => t.isRight = true) q) →
      ∀ pk, IsQueryBoundP (issuerClient d c b (e 0) pk) (fun t => t.isRight = true) q :=
  ⟨retained d c j b e,accepted_explained d c j b e,unforgeability d c j b e,
    issuer_calls d c b (e 0)⟩

end Socket.Credential.Disclosure.Abstract.Issuance
