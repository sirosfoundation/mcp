-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmSeparateBoth
import DeviceBinding.DatePmClient
import DeviceBinding.BbsDatePmStep

/-! # Equality of the native plugin programs on honest packet constructors

Use one common opening vector, DATE tape, PM mask and plugin replies.
Each core keeps its own key, signature, challenge and randomness.
This concerns packet construction after any admission and retry gates. -/

namespace DeviceBinding.DatePm.Disjoint
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)
open AcceptedTranscript.G2 BbsVectorPrivacy
variable (M : Fin 6 → BLSScalar) (d : BindingDigest)
local notation "B" => BbsDatePm.Config.toConfig (bbs p n)
variable (a : BlsG1) (e : BLSScalar)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (v : BLSScalarˣ)
    (t : (ps p).Tape)
    (r : Nonzero BLSScalar × Nonzero BLSScalar)
    (m : Masks BLSScalar 5 3) (u₁ u₂ uD uP : FieldWord)
local notation "S" => single p n M d
local notation "W" => witness p n M a e
local notation "C" => bbs p n
local notation "P" => ps p
local notation "T" => BbsDate.Config.Single.install S (BbsDate.Config.Single.actual S W t.two.opening)
local notation "U" => BbsDate.Config.Single.opened W t.two.opening
local notation "H" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig P) base M sk v

noncomputable def bbsReturn :=
  let ann := BbsVectorPrivacy.first (T).stmt U r m
  let z := respond U r (scalarAnswer u₁) m
  let o := (T).pack ann z u₁ ((T).dateAnswer U t.two.date uD)
  (C).response S U o t.mask uP

noncomputable def psReturn :=
  (P).answer H (S).ds.nonce d t p.cyclic (PSDatePm.Config.words u₂ uD uP)

local notation "X" => bbsReturn p n M d a e t r m u₁ uD uP
local notation "Y" => psReturn p n M d base sk v t u₂ uD uP

theorem sameReturns : SameFields (X).1 (Y).1 := by
  refine ⟨?_,rfl,rfl,rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · exact same_nym p n M d a e
  · have eq : (C).seedOpen S U = (P).pmOpening H t := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (fun w => (⟨scalarAnswer uP,
      Pseudonym.responseShift (scalarAnswer uP) w t.mask⟩ : Pseudonym.Proof BLSScalar 2)) eq

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

theorem sameClients :
    bbsClient C (X).1 pair (X).2 = psClient P (Y).1 pair (Y).2 := by
  apply same_program _ _ _ _ _ _ _ (same p n)
    (sameReturns p n M d a e base sk v t r m u₁ u₂ uD uP)
  intro i
  fin_cases i <;> rfl

end DeviceBinding.DatePm.Disjoint
