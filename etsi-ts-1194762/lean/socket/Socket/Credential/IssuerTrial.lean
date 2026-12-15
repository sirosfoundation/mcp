-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Probability

/-! # Public issuer adversaries and their scored advantages

Both reductions receive the sampled public key and use only a signing
oracle and private randomness. The challenger provides the domain from
that public key. It checks success against its own log and secret.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


variable {W : Type}

/-- Outputs in the issuer experiment are unconstrained. Only successful
signatures enter the encoded log, including repeated vectors. -/
noncomputable def issuerTrial
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) W) :
    ProbComp (I.Key × W × List (Fin L → F)) := do
  let k ← J.keyGen
  (fun r => (k, r)) <$> (simulateQ (J.signImpl k) (attack (I.pk k))).run []

noncomputable def publicMap (report : ExtOut Out Proof → W) (pk : I.Public) :=
  report <$> X.forwarded A q₂ pk

theorem publicMap_world (report : ExtOut Out Proof → W) :
    issuerTrial J (X.publicMap A q₂ report) =
      (fun z => (z.1.1, report z.1.2.2.2, z.1.2.1.map fun M => X.frame.enc ∘ M)) <$>
        X.recovery J A q₂ := by
  simp only [issuerTrial, publicMap, recovery, map_bind, Functor.map_map]
  refine bind_congr fun k => ?_
  simp only [simulateQ_map, StateT.run_map, forwarded_world, Functor.map_map]
  rfl

def authOut : ExtOut Out Proof → Option ((Fin L → F) × I.Auth)
  | some (o, π) => match X.core o (π 0) with
    | .inl v => some (v.values, v.witness)
    | .inr _ => none
  | none => none

def failOut : ExtOut Out Proof → Option I.Failure
  | some (o, π) => match X.core o (π 0) with
    | .inl _ => none
    | .inr b => some b
  | none => none

def IsForgery (I : Scheme F L) (k : I.Key)
    (out : Option ((Fin L → F) × I.Auth)) (log : List (Fin L → F)) : Prop :=
  ∃ m w, out = some (m,w) ∧ I.verifies k (I.domain (I.pk k)) m w ∧ m ∉ log

def IsFailure (I : Scheme F L) (k : I.Key) (out : Option I.Failure) : Prop :=
  ∃ b, out = some b ∧ I.failed k (I.domain (I.pk k)) b

noncomputable def forgeAdv
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L)
      (Option ((Fin L → F) × I.Auth))) : ℝ≥0∞ :=
  Pr{let z ← issuerTrial J attack}[IsForgery I z.1 z.2.1 z.2.2]

noncomputable def failAdv
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L)
      (Option I.Failure)) : ℝ≥0∞ :=
  Pr{let z ← issuerTrial J attack}[IsFailure I z.1 z.2.1]

noncomputable def forger := X.publicMap A q₂ X.authOut
noncomputable def reporter := X.publicMap A q₂ X.failOut

theorem forgeAdv_eq :
    forgeAdv J (X.forger A q₂) =
      Pr{let z ← X.recovery J A q₂}[
        IsForgery I z.1.1 (X.authOut z.1.2.2.2) (z.1.2.1.map fun M => X.frame.enc ∘ M)] := by
  rw [forgeAdv, forger, publicMap_world, prEvent_map]

theorem failAdv_eq :
    failAdv J (X.reporter A q₂) =
      Pr{let z ← X.recovery J A q₂}[IsFailure I z.1.1 (X.failOut z.1.2.2.2)] := by
  rw [failAdv, reporter, publicMap_world, prEvent_map]

end Socket.Credential.Pair
