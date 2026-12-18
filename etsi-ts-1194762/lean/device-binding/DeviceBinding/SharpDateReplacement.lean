-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateExample

/-! A direct substitution check at one common public DATE input.
The supplied digest is part of this test. For distinct issuer contexts
and recomputed digests, see Fixture.all_accept instead. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Fixture

def given (digest : BindingDigest) : Recipe := fun _ _ _ _ => digest

variable (b : Basis) (digest : BindingDigest) (tape : Tape request)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (P : PSDate.Address GT 1 1 0 → FieldWord)
  (S : Address → FieldWord)

local notation "BD" => bbsDriver (bbsInput b digest tape) (bbsOracle (S ∘ Address.date))
local notation "PD" => psDriver e (ps b) (psHolder b) nonce digest
  (psTape b tape) (Basis.cyclic b) (psOracle P S)
local notation "SD" => sharpDriver (sharp b) request nonce (sHash (given digest)) S (Basis.cyclic b)
  (tag b) draws 1 tape
local notation "BF" => BbsDate.setting (BbsDate.Config.ports (bbs b) e) (BbsDate.Config.check (bbs b))
local notation "PF" => PSDate.Config.setting (ps b) e

/-- All three use a single hidden value at signed position zero, the same
opening, blindings of the DATE proof and logical DATE replies. The BBS
branch really returns, even though its interface permits a refusal. -/
theorem three_core_swap :
    let date := S ∘ Address.date
    let po := (PD).run date
    let so := (SD).run date
    let view := observe request (gens b)
      (front (sharp b) request nonce (sHash (given digest)) so.points).dateView so.date
    (BD).call = (SD).call ∧ (PD).call = (SD).call ∧
    ∃ bo, (BD).run date = some bo ∧
      (BF).accepts bo (fun i => bbsOracle date ((BF).hashOf i bo)) = true ∧
      (PF).accepts po (fun i => psOracle P S ((PF).hashOf i po)) = true ∧
      verify (sharp b) request nonce (sHash (given digest)) S 1 so = true ∧
      observe request (gens b) ((bbs b).dateView bo.1) bo.1.dateProof = view ∧
      observe request (gens b) ((ps b).dateView po.1) po.1.dateProof = view := by
  have runs := launch b (given digest) tape e P S
  have ok := all_accept b (given digest) tape e P S
  have eq := identical_date b (given digest) tape e P S rfl rfl
  refine ⟨rfl,rfl,bbsOutput b digest tape (S ∘ Address.date),runs.1,ok.2.2.1,?_⟩
  have psEq : (PD).run (S ∘ Address.date) =
      (ps b).wallet (psHolder b) nonce digest (psTape b tape) e b.cyclic (psOracle P S) :=
    runs.2.1
  rw [psEq]
  exact ⟨ok.2.2.2.1,ok.2.2.2.2,eq⟩

end Fixture
end DeviceBinding.SharpDate
