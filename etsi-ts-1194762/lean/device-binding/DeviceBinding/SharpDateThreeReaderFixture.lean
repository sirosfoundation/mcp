-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateThreeReaders
import DeviceBinding.SharpDateExample

/-! Functional regression on the existing three-wallet fixture. Six
separate DATE replies, three independently chosen DATE tapes, and a
recipe permitted to distinguish every issuer context. The fixture's
deliberately related generators carry no binding claim. -/

namespace DeviceBinding.SharpDate.Fixture
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (b : Basis) (h : Recipe) (tb tp ts : Tape request)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def taggedRecipe : Recipe
  | .bbsKey .. => fun _ _ _ => 11
  | .psKey .. => fun _ _ _ => 22
  | .sharpKey .. => fun _ _ _ => 33

omit [DecidableEq GT] in
theorem distinct_roots :
    let a := bRoot b taggedRecipe
    let u := pRoot b taggedRecipe
    let v := sHash taggedRecipe (sharp b) request nonce (common b)
    a ≠ u ∧ u ≠ v ∧ a ≠ v := by
  change (11 : BindingDigest) ≠ 22 ∧ (22 : BindingDigest) ≠ 33 ∧ (11 : BindingDigest) ≠ 33
  decide

private def second (o : Packet) : Replay.Siblings := ⟨o.holder,o.validity,o.date⟩

local notation "A" => bbsInput b (bRoot b h) tb
local notation "B" => bbsOracle (fun _ => 1)
local notation "B₂" => bbsOracle (fun _ => 2)
local notation "X" => bbsOutput b (bRoot b h) tb (fun _ => 1)
local notation "Y" => bbsOutput b (bRoot b h) tb (fun _ => 2)
local notation "P" => (fun _ : PSDate.Address GT 1 1 0 => (3 : FieldWord))
local notation "P₂" => (fun _ : PSDate.Address GT 1 1 0 => (4 : FieldWord))
local notation "S" => (fun _ : Address => (5 : FieldWord))
local notation "S₂" => (fun _ : Address => (6 : FieldWord))
local notation "R" => second (wallet (sharp b) request nonce (sHash h) S₂
  (Basis.cyclic b) (tag b) draws 1 ts)

/-- The date value and blinding are both one. The second BBS# DATE proof
is projected from an actual second wallet packet. The two BBS core
replies are fixed to one so both guards pass. -/
theorem readers_fixture :
    ReaderReuse.BbsReading e A B B₂ X Y (1,1) ∧
    ReaderReuse.PsReading e (ps b) (psHolder b) nonce (pRoot b h) (psTape b tp)
      b.cyclic P P₂ (1,1) ∧
    ReaderReuse.SharpReading (sharp b) request nonce (sHash h) b.cyclic
      (tag b) draws 1 ts S S₂ R 1 (1,1) := by
  refine ReaderReuse.three_readers e A B B₂ X Y (ps b) (psHolder b) nonce (pRoot b h)
    (psTape b tp) b.cyclic P P₂ (sharp b) request nonce (sHash h) b.cyclic
    (tag b) draws 1 ts S S₂ R 1
    (bbs_success b (bRoot b h) tb (fun _ => 1)) (bbs_success b (bRoot b h) tb (fun _ => 2))
    (psReady b e) (ready b) rfl ?_ ?_ ?_ rfl rfl
  · exact (by decide : scalarAnswer 1 ≠ scalarAnswer 2)
  · exact (by decide : scalarAnswer 3 ≠ scalarAnswer 4)
  · exact (by decide : scalarAnswer 5 ≠ scalarAnswer 6)

end DeviceBinding.SharpDate.Fixture
