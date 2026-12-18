-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRowSupported
import DeviceBinding.SharpHonestStrategy

/-! A public DATE address computed after installation. The public
parameters supply the digest context. No credential, signing draw or
issuer secret is needed to pick the address. -/

namespace DeviceBinding.SharpDate.Privacy.IssuerRow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => PairTest.registration b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 old
local notation "M" => Fixture.common b

def addr (p : Parameters) : Address := Row.cell b (fun _ => hash p) old

theorem tagged (p : Parameters) :
    addr b hash old p = Address.date (dateKey D (Fixture.gens b)
      ⟨M,hash p D N M,N⟩ b.cyclic (1,1) 0) := rfl

/-- At these fixed opening, request, tape and nonce, the digest
is precisely the variable part of the address. -/
theorem eq_iff (p q : Parameters) :
    addr b hash old p = addr b hash old q ↔ hash p D N M = hash q D N M := by
  rw [tagged,tagged]
  constructor
  · intro h
    exact congrArg DateRangePortStatement.digest
      ((D).payload_inj (Address.date.inj h)).1
  · intro eq
    rw [eq]

theorem at_one :
    addr b hash old ((R).parameters 1) = Row.cell b hash old := by
  rw [(PairTest.unchanged_at_one b).1]
  rfl

theorem installed_payload (p : Parameters) (hp : (R).Installed p)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1)) :
    Opens p.pg M ((1 : BLSScalar),1) ∧ addr b hash old p =
      Address.date (dateKey D p.pg ⟨M,hash p D N M,N⟩ cyclic (1,1) 0) := by
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp hp
  exact ⟨rfl,rfl⟩

variable (k : BLSScalarˣ) (e : BLSScalar)
local notation "P" => Registration.parameters R k
local notation "L" => Registration.policy R P

/-- The issued row really accompanies an eligible, supported draw.
At that draw the prior address is its third honest query. -/
theorem signed {a : Honest.Entry ℕ} (hit : Honest.issue P k L 1 b.g e = some a) :
    let w := Honest.credential 1 a.input a.reply
    a.raw = 1 ∧ a.input = (b.g,1) ∧ a.reply.2 = e ∧
    Honest.Logged P k L 1 b.g a ∧
    Row.draw ∈ support (Honest.draws D) ∧
    Eligible P D w Row.draw.t Row.draw.rho k ∧
    Honest.keep P w Row.draw.t Row.draw.rho = true ∧
    (walletPoints P N w Row.draw.t Row.draw.rho).commitment = M ∧
    Opens (P).pg M (w.value,Row.draw.rho) ∧
    Honest.queries P D N hash (R).cyclic w Row.draw 2 = addr b hash old P := by
  obtain ⟨raw,inp,coin,log,ok⟩ := Branch.ready b k e 0 hit
  dsimp only
  rw [inp]
  exact ⟨raw,rfl,coin,log,Row.supported_draw,ok,
    decide_eq_true ⟨smul_ne_zero ok.blind ok.issued.holderBase,ok.point⟩,rfl,rfl,rfl⟩

/-- Every actual challenge-word triple on that same signed draw
recomputes precisely this DATE query. -/
theorem returned {a : Honest.Entry ℕ} (hit : Honest.issue P k L 1 b.g e = some a)
    (u v z : FieldWord) :
    let w := Honest.credential 1 a.input a.reply
    Replay.key P D N hash (Honest.answer P D N hash (R).cyclic w Row.draw u v z) 2 =
      addr b hash old P := by
  let w := Honest.credential 1 a.input a.reply
  have h := signed b hash old k e hit
  exact (congrFun (keys_answer P D N hash (R).cyclic w Row.draw u v z) 2).trans
    h.2.2.2.2.2.2.2.2.2

theorem different (l : BLSScalarˣ) (ne : hash P D N M ≠ hash ((R).parameters l) D N M) :
    k ∈ support Honest.Online.keys ∧ l ∈ support Honest.Online.keys ∧
    addr b hash old P ≠ addr b hash old ((R).parameters l) :=
  ⟨Branch.key_support k,Branch.key_support l,mt (eq_iff b hash old _ _).mp ne⟩

/-- A public two-value tag for testing the dependence on the issuer.
This is a typed digest rule with no hash security claim. -/
def exampleDigest : Digest :=
  fun p _ _ _ => if p.issuer = (Fixture.sharp b).issuer then 0 else 1

theorem two_keys :
    (1 : BLSScalarˣ) ∈ support Honest.Online.keys ∧ Example.second ∈ support Honest.Online.keys ∧
    addr b (exampleDigest b) old ((R).parameters 1) ≠
      addr b (exampleDigest b) old ((R).parameters Example.second) := by
  refine different b (exampleDigest b) old 1 Example.second ?_
  have ne : ((R).parameters Example.second).issuer ≠ (Fixture.sharp b).issuer :=
    (Example.at_two b).1
  unfold exampleDigest
  rw [(PairTest.unchanged_at_one b).1,ite_eq_left rfl,ite_eq_right ne]
  exact zero_ne_one

theorem cache_one [DecidableEq Address] (word : FieldWord) :
    (fun j => if j = addr b hash old ((R).parameters 1) then some word else none) =
      Row.initial b hash old word := by
  rw [at_one]
  rfl

end DeviceBinding.SharpDate.Privacy.IssuerRow
