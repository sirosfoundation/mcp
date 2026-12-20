-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateProfile

/-! # What remains identical when replacing the credential core

On common commitments, nonce, DATE randomness, digest and actual DATE
answer, the two packet constructors give the same DATE reader and check.
The credential announcements and challenges can differ. The comparison
is of the two constructors after the BBS gates. No distribution is
conditioned on acceptance. Recomputing a different digest necessarily
changes the DATE address, even with the same signed value and coins. -/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce) (M : Record) (a : BlsG1) (c : BLSScalar)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)

local notation "K" => PS.publicKey p.bp₂ sk
local notation "B" => bb p n
local notation "P" => pp p K
local notation "W" => DatePm.Ordered.witness p n M a c
local notation "Y" => PSDate.Config.issuedHolder P base M sk u

variable (t : (pp p (PS.publicKey p.bp₂ sk)).Tape)
  (r : Nonzero BLSScalar × Nonzero BLSScalar)
  (m : Masks BLSScalar 5 2) (left right date : FieldWord) (d : BindingDigest)

local notation "S" => input p n M d
local notation "T" => BbsDate.Config.Single.install S (BbsDate.Config.Single.actual S W t.opening)
local notation "U" => BbsDate.Config.Single.opened W t.opening

noncomputable def bbsPacket :=
  (T).pack (first (T).stmt U r m) (respond U r (scalarAnswer left) m) left
    ((T).dateAnswer U t.date date)

noncomputable def psPacket :=
  (P).answer Y (S).ds.nonce d t p.cyclic (PSDate.Config.words right date)

local notation "X₁" => bbsPacket p n M a c sk t r m left date d
local notation "X₂" => psPacket p n M base sk u t right date d

theorem shared_points :
    (S).actual W t.opening = (P).vector Y t.opening := by
  funext i
  fin_cases i <;> rfl

theorem sameReturns : SameFields (X₁).1 (X₂).1 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  funext j
  fin_cases j <;> rfl

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "F" => BbsDate.setting (BbsDate.Config.ports B e) (BbsDate.Config.check B)
local notation "G" => PSDate.Config.setting P e

theorem same_local (sibling : Agm.Range.Proof BLSScalar BlsG1) (answer : FieldWord) :
    (∃ h : ByteArray, (F).hashOf 1 X₁ = (1,h) ∧ (G).hashOf 1 X₂ = .inr h) ∧
    ((F).fs 1).accepts ((F).stmt 1 X₁) ((F).proof 1 X₁) answer =
      ((G).fs 1).accepts ((G).stmt 1 X₂) ((G).proof 1 X₂) answer ∧
    ((B).plugin e).extract ((B).dateView (X₁).1) (X₁).1.dateProof sibling =
      (P).plugin.extract ((P).dateView (X₂).1) (X₂).1.dateProof sibling := by
  have cfg := (registration p n K).1
  have h := sameReturns p n M a c base sk u t r m left right date d
  exact ⟨challenge _ _ _ _ e (X₁).2 (X₂).2 cfg h,
    verifier _ _ _ _ e (X₁).2 (X₂).2 cfg h rfl answer,
    reader _ _ _ _ e cfg h sibling⟩

/-- Equality of native DATE query payloads is equivalent to equality
of the supplied digests on this coupled preparation. -/
theorem same_address_iff (other : BindingDigest) :
    (∃ h : ByteArray, (F).hashOf 1 X₁ = (1,h) ∧
      (G).hashOf 1 (psPacket p n M base sk u t right date other) = .inr h) ↔ d = other := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    let x := (X₁).1
    let y := (psPacket p n M base sk u t right date other).1
    let cfg := (B).date
    have eq₁ : cfg.payload ((B).dateView x)
        ((cfg.fs p.ped).firstMsg ((B).dateView x) x.dateProof) = h := congrArg Prod.snd h₁
    have eq₂ : cfg.payload ((P).dateView y)
        ((cfg.fs p.ped).firstMsg ((P).dateView y) y.dateProof) = h := Sum.inr.inj h₂
    exact congrArg DateRangePortStatement.digest (cfg.payload_inj (eq₁.trans eq₂.symm)).1
  · rintro rfl
    exact challenge _ _ _ _ e (X₁).2 (X₂).2 (registration p n K).1
      (sameReturns p n M a c base sk u t r m left right date d)

theorem rebuilt_address_iff :
    let points := (P).vector Y t.opening
    let nonce := (input p n M 0).ds.nonce
    let db := digestAt p.digest (B).context nonce points
    let dp := digestAt p.digest (P).context nonce points
    (∃ h : ByteArray,
      (F).hashOf 1 (bbsPacket p n M a c sk t r m left date db) = (1,h) ∧
      (G).hashOf 1 (psPacket p n M base sk u t right date dp) = .inr h) ↔ db = dp :=
  same_address_iff p n M a c base sk u t r m left right date _ e _

/- The wallet queries themselves, before any response or post-read
rejection. The first coordinate of the BBS address is its DATE tag. -/
omit [DecidableEq GT] in
theorem actual_queries_iff :
    let db := digestAt p.digest (B).context (S).ds.nonce ((S).actual W t.opening)
    let dp := digestAt p.digest (P).context (S).ds.nonce ((P).vector Y t.opening)
    let b := ((S).route (recipeBbs p.digest) ((S).actual W t.opening)).install
      ((S).actual W t.opening)
    let q := b.dateAddress U t.date
    q.1 = 1 ∧ ((P).queries Y (S).ds.nonce dp t e p.cyclic 1 = .inr q.2 ↔ db = dp) := by
  dsimp only
  constructor
  · rfl
  · let nonce := (S).ds.nonce
    let db := digestAt p.digest (B).context nonce ((S).actual W t.opening)
    let dp := digestAt p.digest (P).context nonce ((P).vector Y t.opening)
    let addr (g : BindingDigest) :=
      (P).queries Y nonce g t e p.cyclic 1
    let key (g : BindingDigest) :=
      let s := (P).dateStatement Y nonce g t
      (P).date.payload s (portDateFirst (P).date
        (DateRange.first (dateModel (P).date p.ped s p.cyclic)
          (dateWitness (P).date ((P).openingAtDate Y t)) t.date))
    change addr dp = Sum.inr (key db) ↔ db = dp
    constructor
    · intro h
      have E : key dp = key db := Sum.inr.inj h
      exact congrArg DateRangePortStatement.digest ((P).date.payload_inj E.symm).1
    · intro h
      rw [h]
      rfl

end DeviceBinding.DateComparison.Six
