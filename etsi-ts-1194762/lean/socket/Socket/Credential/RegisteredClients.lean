-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RegisteredProjection

/-! # Public clients for one successful issuance

The signature client forwards admitted requests to the issuer oracle
and then uses the core reader only. The commitment client simulates a
fresh issuer under the challenger's parameters. The encoding client
runs the experiment locally and returns two raw values. No reader gets
a private tape of the issuer or an external success test. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance

open OracleComp OracleSpec ENNReal Independent

variable {F R U G Raw Context T State A B Nonce Claim : Type}
  {L N P : ℕ} {S Y : Fin (P+1) → Type} {I : Scheme F L}
  (d : Layout F R U G Raw I.Public I.Auth Context Nonce Claim L N S Y)
  (c : Commitment F R U G) (j : Machine I A B State)
  (b : Wallet Raw A B U I.Public T G Nonce Claim L N S Y)
  (e : Readers d b)

local notation "Input" => Data I.Public U T Nonce S
local notation "Log" => List (Record Raw L)
local notation "Base" => I.Key × Log × Input
local notation "Auth" => Option ((Fin L → F) × I.Auth)

def afterNonce (r : LocalReader d b 0) (pk : I.Public) (z : Environment U S) (t : T) :
    ProbComp Auth := do
  let n ← d.nonce
  let v : Input := (pk,z,t,n)
  auth (active d b v) <$> r v

noncomputable def issuerClient (r : LocalReader d b 0) (pk : I.Public) :=
  publicProgram d.policy (parameters d c) b.before (afterNonce d b r) pk

theorem issuer_calls (r : LocalReader d b 0) (s : ℕ)
    (bound : ∀ pk z, IsQueryBoundP (b.before pk z) (fun q => q.isRight = true) s)
    (pk : I.Public) :
    IsQueryBoundP (issuerClient d c b r pk) (fun q => q.isRight = true) s :=
  public_calls _ _ _ _ s bound pk

def SignatureWin (k : I.Key) (out : Auth) (log : List (Fin L → F)) : Prop :=
  ∃ m a, out = some (m,a) ∧ d.verify (I.pk k) m a ∧ m ∉ log

noncomputable def issuerAdvantage (r : LocalReader d b 0) : ℝ≥0∞ :=
  Pr{let z ← Pair.machineTrial j (issuerClient d c b r)}[SignatureWin d z.1 z.2.1 z.2.2]

def authOutput (z : Full d b) : I.Key × Auth × List (Fin L → F) :=
  (z.1.1,auth (active d b z.1.2.2) (z.2 0),z.1.2.1.map d.policy.code)

theorem issuer_law :
    Pair.machineTrial j (issuerClient d c b (e 0)) =ᵈ authOutput d b <$> joint d c j b e := by
  let f := fun y : (Σ z : Base, Option (Evidence (active d b z.2.2) R 0)) =>
    (y.1.1,auth (active d b y.1.2.2) y.2,y.1.2.1.map d.policy.code)
  have cut := (projected d c j b e 0).map f
  rw [Functor.map_map] at cut
  refine (public_trace (parameters d c) j d.policy b.before (afterNonce d b (e 0))).trans
    (EvalDistEq.trans ?_ cut.symm)
  simp only [trial,original,afterNonce,map_bind,bind_assoc,pure_bind,Functor.map_map]
  rfl

theorem issuer_win :
    issuerAdvantage d c j b (e 0) =
      Pr{let z ← joint d c j b e}[
        SignatureWin d z.1.1 (auth (active d b z.1.2.2) (z.2 0)) (z.1.2.1.map d.policy.code)] := by
  rw [issuerAdvantage,(issuer_law d c j b e).prEvent_eq,prEvent_map]
  rfl

variable [DecidableEq F]

noncomputable def bindingClient (u : U) : ProbComp (Option (OpeningPair F R)) := do
  let s ← packages (d.params u)
  let a ← startAt j d.policy b.before (u,s)
  let n ← d.nonce
  let v : Input := (I.pk a.1,(u,s),a.2.1,n)
  compareOpenings (active d b v) <$> packages (fun i => e i v)

noncomputable def bindingAdvantage : ℝ≥0∞ :=
  Pr{let z ← (c.setup >>= fun u => Prod.mk u <$> bindingClient d j b e u)}[Win c z.1 z.2]

theorem binding_law :
    (c.setup >>= fun u => Prod.mk u <$> bindingClient d j b e u) =
    (fun z => (z.1.2.2.2.1.1,compareOpenings (active d b z.1.2.2) z.2)) <$> joint d c j b e := by
  simp only [joint,original,trace,parameters,bindingClient,bind_assoc,map_bind,bind_map_left,
    pure_bind,Functor.map_map]

variable [DecidableEq Raw]

noncomputable def encodingClient (r : LocalReader d b 0) : ProbComp (Option (Raw × Raw)) := do
  let z ← trial d c j b 0 r
  let v := z.1.2.2
  pure (report (active d b v) d.policy (d.rules v.1 v.2.2.2 (b.after v).1) z.1.2.1 z.2)

noncomputable def encodingAdvantage (r : LocalReader d b 0) : ℝ≥0∞ :=
  Pr{let out ← encodingClient d c j b r}[Collision d.policy out]

theorem encoding_law :
    encodingClient d c j b (e 0) =ᵈ
      (fun z => let v := z.1.2.2
                report (active d b v) d.policy (d.rules v.1 v.2.2.2 (b.after v).1) z.1.2.1 (z.2 0)) <$>
        joint d c j b e := by
  let f := fun z : (Σ z : Base, Option (Evidence (active d b z.2.2) R 0)) =>
    let v := z.1.2.2
    report (active d b v) d.policy (d.rules v.1 v.2.2.2 (b.after v).1) z.1.2.1 z.2
  have law := (projected d c j b e 0).symm.map f
  rw [Functor.map_map] at law
  rw [map_eq_bind_pure_comp] at law
  exact law

end Socket.Credential.Disclosure.Abstract.Issuance
