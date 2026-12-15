-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleProfile

/-! # Exact comparison of the two rebuilt predicate addresses

The native payloads include the digest. For each of the two roles
the addresses agree exactly when the recomputed digests agree, on
aligned preparation coins. Equal addresses here give the same native
verifier client and extraction results at the same local replies and
sibling proofs. The core words, coins, signatures and keys may differ.
The constructors are compared after their gates. -/

namespace DeviceBinding.TripleProfile
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy AnonymousEnrollment
open OracleComp OracleSpec ENNReal DatePm.Ordered
open DateComparison.Six (Record Points VectorKey contextBbs contextPs)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce) (k : VectorKey)


variable (M : Record) (a : BlsG1) (c : BLSScalar)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)

local notation "K" => PS.publicKey p.bp₂ sk
local notation "B" => left p n
local notation "P" => right p K
local notation "S" => template p n M
local notation "W" => witness p n M a c
local notation "Y" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig P) base M sk u

variable (t : (right p (PS.publicKey p.bp₂ sk)).Tape)
  (r : Nonzero BLSScalar × Nonzero BLSScalar)
  (m : Masks BLSScalar 5 2) (l g day pm : FieldWord) (d : BindingDigest)

local notation "V" => PSDate.Config.vector (PSDatePm.Config.toConfig P) Y (PSDate.Config.Tape.opening (PSDatePm.Config.Tape.two t))
local notation "U" => BbsDate.Config.Single.opened W (PSDate.Config.Tape.opening (PSDatePm.Config.Tape.two t))
local notation "D" => BbsDate.Config.Single.actual S W (PSDate.Config.Tape.opening (PSDatePm.Config.Tape.two t))
local notation "T" => BbsDate.Config.Single.route S (fun _ _ _ _ => d) D
local notation "Z" => BbsDate.Config.Single.install T D

noncomputable def bbsReturn :=
  let ann := first (Z).stmt U r m
  let z := respond U r (scalarAnswer l) m
  let o := (Z).pack ann z l ((Z).dateAnswer U t.two.date day)
  (B).response T U o t.mask pm

noncomputable def psReturn :=
  (P).answer Y (S).ds.nonce d t p.cyclic (PSDatePm.Config.words g day pm)

local notation "X" => bbsReturn p n M a c sk t r m l day pm d
local notation "R" => psReturn p n M base sk u t g day pm d

theorem points : D = V := by
  funext i
  fin_cases i <;> rfl

theorem sameFields : DatePm.SameFields (X).1 (R).1 := by
  refine ⟨points p n M a c base sk u t,rfl,rfl,rfl,(computed p n K M a c).1,?_⟩
  have eq : (B).seedOpen T U = (P).pmOpening Y t := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun w => (⟨scalarAnswer pm,
    Pseudonym.responseShift (scalarAnswer pm) w t.mask⟩ : Pseudonym.Proof BLSScalar 2)) eq

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "F" => BbsDatePm.setting (BbsDatePm.Config.ports B e) (BbsDatePm.Config.check B)
local notation "G" => PSDatePm.Config.setting P e

theorem identical (sibling : Agm.Range.Proof BLSScalar BlsG1) (mask : Pseudonym.Proof BLSScalar 2) :
    DatePm.bbsClient B (X).1 e (X).2 = DatePm.psClient P (R).1 e (R).2 ∧
    ((B).plugins e 0).extract ((B).dateView (X).1) (X).1.dateProof sibling =
      ((P).plugins 0).extract ((P).dateView (R).1) (R).1.dateProof sibling ∧
    ((B).plugins e 1).extract ((B).pmView (X).1) (X).1.pmProof mask =
      ((P).plugins 1).extract ((P).pmView (R).1) (R).1.pmProof mask := by
  have h := sameFields p n M a c base sk u t r m l g day pm d
  have i := (installed p n K).1
  refine ⟨DatePm.same_program _ _ _ _ _ _ _ i h ?_,DatePm.readers _ _ _ _ e i h sibling mask⟩
  intro j
  fin_cases j <;> rfl

theorem address_iff (other : BindingDigest) (i : Fin 2) :
    (∃ h : ByteArray, (F).hashOf i.succ X = .inr (i,h) ∧
      (G).hashOf i.succ (psReturn p n M base sk u t g day pm other) = .inr (i,h)) ↔ d = other := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    let x := (X).1
    let y := (psReturn p n M base sk u t g day pm other).1
    fin_cases i
    · let cfg := (B).date
      have eq₁ : cfg.payload ((B).dateView x)
          ((cfg.fs p.ped).firstMsg ((B).dateView x) x.dateProof) = h :=
        congrArg Prod.snd (Sum.inr.inj h₁)
      have eq₂ : cfg.payload ((P).dateView y)
          ((cfg.fs p.ped).firstMsg ((P).dateView y) y.dateProof) = h :=
        congrArg Prod.snd (Sum.inr.inj h₂)
      exact congrArg DateRangePortStatement.digest (cfg.payload_inj (eq₁.trans eq₂.symm)).1
    · let cfg := (B).pm
      have eq₁ : cfg.payload ((B).pmView x)
          ((cfg.fs p.ped).firstMsg ((B).pmView x) x.pmProof) = h :=
        congrArg Prod.snd (Sum.inr.inj h₁)
      have eq₂ : cfg.payload ((P).pmView y)
          ((cfg.fs p.ped).firstMsg ((P).pmView y) y.pmProof) = h :=
        congrArg Prod.snd (Sum.inr.inj h₂)
      exact congrArg PolynomialPseudonymPortStatement.digest (cfg.payload_inj (eq₁.trans eq₂.symm)).1
  · rintro rfl
    exact DatePm.challenge _ _ _ _ e (X).2 (R).2 (installed p n K).1
      (sameFields p n M a c base sk u t r m l g day pm d) i

theorem rebuilt_iff (i : Fin 2) :
    let db := digest p (M 0) ((B).nym S W) (B).context (S).ds.nonce D
    let dp := digest p (M 0) ((P).nym Y) (P).context (S).ds.nonce V
    (∃ h : ByteArray,
      (F).hashOf i.succ (bbsReturn p n M a c sk t r m l day pm db) = .inr (i,h) ∧
      (G).hashOf i.succ (psReturn p n M base sk u t g day pm dp) = .inr (i,h)) ↔
      db = dp :=
  address_iff p n M a c base sk u t r m l g day pm _ e _ i

end DeviceBinding.TripleProfile
