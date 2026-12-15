-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RegisteredAttribution

/-! # Attribution for readers with shared randomness

To transfer the issuer and encoding reductions one needs only the law
of the retained original and the returned core opening. Other readers
can share random choices with the core reader. The binding client and
the local error analysis must use their actual joint distribution. -/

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

abbrev One (i : Fin (P+1)) := Σ z : Base, Option (Evidence (active d b z.2.2) R i)

def select (i : Fin (P+1)) (z : Full d b) : One d b i := ⟨z.1,z.2 i⟩

def failed (z : Full d b) := ∃ i, Miss d c b i z.1.2.2 (z.2 i)

variable (r : LocalReader d b 0) (p : ProbComp (Full d b))

theorem issuer (score : select d b 0 <$> p =ᵈ trial d c j b 0 r) :
    issuerAdvantage d c j b r =
      Pr{let z ← p}[
        SignatureWin d z.1.1 (auth (active d b z.1.2.2) (z.2 0)) (z.1.2.1.map d.policy.code)] := by
  let f := fun y : One d b 0 =>
    (y.1.1,auth (active d b y.1.2.2) y.2,y.1.2.1.map d.policy.code)
  have cut := score.symm.map f
  rw [Functor.map_map] at cut
  have E : Pair.machineTrial j (issuerClient d c b r) =ᵈ authOutput d b <$> p := by
    refine (public_trace (parameters d c) j d.policy b.before (afterNonce d b r)).trans
      (EvalDistEq.trans ?_ cut)
    simp only [trial,original,afterNonce,map_bind,bind_assoc,pure_bind,Functor.map_map]
    rfl
  rw [issuerAdvantage,E.prEvent_eq,prEvent_map]
  rfl

variable [DecidableEq F]

def reports (z : Full d b) :=
  (z.1.2.2.2.1.1,compareOpenings (active d b z.1.2.2) z.2)

variable [DecidableEq Raw]

theorem encoding (score : select d b 0 <$> p =ᵈ trial d c j b 0 r) :
    encodingClient d c j b r =ᵈ
      (fun z => let v := z.1.2.2
                report (active d b v) d.policy (d.rules v.1 v.2.2.2 (b.after v).1) z.1.2.1 (z.2 0)) <$>
        p := by
  let f := fun z : One d b 0 =>
    let v := z.1.2.2
    report (active d b v) d.policy (d.rules v.1 v.2.2.2 (b.after v).1) z.1.2.1 z.2
  have law := score.symm.map f
  rw [Functor.map_map] at law
  rw [map_eq_bind_pure_comp] at law
  exact law

theorem attributable (retained : Sigma.fst <$> p =ᵈ original d c j b)
    (score : select d b 0 <$> p =ᵈ trial d c j b 0 r) :
    Pr{let z ← p}[accepts d b z.1.2.2 ∧ ¬ Certified d c b z] ≤
      Pr{let z ← p}[failed d c b z] +
      (issuerAdvantage d c j b r + (encodingAdvantage d c j b r +
        Pr{let z ← reports d b <$> p}[Win c z.1 z.2])) := by
  rw [issuer d c j b r p score,encodingAdvantage,(encoding d c j b r p score).prEvent_eq,
    prEvent_map,prEvent_map]
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add le_rfl
      ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))))
  rintro ⟨z,y⟩ hz ⟨pass,missing⟩
  have reached : z ∈ support (original d c j b) := by
    rw [← support_eq_of_evalDistEq retained,support_map]
    exact ⟨_,hz,rfl⟩
  obtain ⟨key,log⟩ := origin d c j b reached
  let v := z.2.2
  let out := b.after v
  let x := active d b v
  let rules := d.rules v.1 v.2.2.2 out.1
  by_cases good : ∀ i, Guarded x c d.policy rules v.2.1.1 v.1 out.2.1 i (y i)
  · have cases := attribution x c d.policy rules v.2.1.1 v.1 out.2.1 z.2.1 y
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
    exact Or.inl ⟨i,pass i,bad⟩

end Socket.Credential.Disclosure.Abstract.Issuance.Shared
