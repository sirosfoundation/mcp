-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestRawAt
import DeviceBinding.SharpHonestProbe

/-! Two support tests on the same typed signing equation. Repeated
successful requests can fix the same raw value and return different
responses. A policy with a non-injective encoding also admits two raw
values giving the very same reply. Both tests retain the full log. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec
namespace RawAt.Test

variable (b : Fixture.Basis)
local notation "P" => Fixture.sharp b
local notation "W" => Fixture.tag b
local notation "σ" => (Credential.tag W,Credential.exponent W)

theorem fixture_injective (pk : BlsG1) : InjectiveAt fixturePolicy pk := by
  intro m n v hm hn em en
  have ml : m < blsOrder :=
    lt_of_le_of_lt (of_decide_eq_true hm : m ≤ 3) (by decide : 3 < blsOrder)
  have nl : n < blsOrder :=
    lt_of_le_of_lt (of_decide_eq_true hn : n ≤ 3) (by decide : 3 < blsOrder)
  change (if m < blsOrder then some (m : BLSScalar) else none) = some v at em
  change (if n < blsOrder then some (n : BLSScalar) else none) = some v at en
  rw [ite_eq_left ml] at em
  rw [ite_eq_left nl] at en
  have h := congrArg ZMod.val (Option.some.inj (em.trans en.symm))
  rw [ZMod.val_natCast_of_lt ml,ZMod.val_natCast_of_lt nl] at h
  exact h

theorem input : inputOf P W = (b.g,1) :=
  Prod.ext (one_smul (BLSScalar) b.g) rfl

theorem duplicate :
    ∃ a c : Entry ℕ, ([some a.reply,none,none,some c.reply],[a,c]) ∈
      support (challenge P 1 fixturePolicy (probe b.g)) ∧
      a.input = inputOf P W ∧ c.input = a.input ∧ c.raw = a.raw ∧
      a.reply = σ ∧ c.reply ≠ σ := by
  obtain ⟨a,c,ia,ic,ea,ec,hlog,obs⟩ := two_successes b
  have hz := probe_supported b
  rw [hlog,obs] at hz
  have law := challenge_logged P 1 fixturePolicy (probe b.g) hz
  have hit := ia.trans (input b).symm
  have valid := (Fixture.ready b).issued
  obtain ⟨_,rows⟩ := matching_rows P 1 fixturePolicy W [a,c] valid
    (fixture_injective _) law (a := a) (by simp) hit
  obtain ⟨raw,reply⟩ := rows c (by simp) (ic.trans hit)
  exact ⟨a,c,hz,hit,ic,raw,(same_reply P 1 fixturePolicy W valid
    (law a (by simp)) hit).mpr ea,fun h => (by decide : (2 : BLSScalar) ≠ 1)
      (ec.symm.trans (reply.mp h))⟩

def collapsed : Policy Bool := ⟨fun _ _ => true,fun _ => some 1⟩

theorem not_injective : ¬ InjectiveAt collapsed b.g :=
  fun h => Bool.false_ne_true (h false true 1 rfl rfl rfl rfl)

def row (m : Bool) : Entry Bool := ⟨(P).issuer,(P).domain,m,(b.g,1),σ⟩

theorem both_issue (m : Bool) : issue P 1 collapsed m b.g 1 = some (row b m) := by
  have req : request collapsed m b.g = some (b.g,1) :=
    (request_iff _ _ _ _).mpr ⟨rfl,b.nz,rfl,rfl⟩
  have h := valid_reply P 1 W (Fixture.ready b).issued
  rw [input b] at h
  change sign P 1 (b.g,1) 1 = some σ at h
  simp [issue,req,h,row]

def askTwo (_ : Parameters) :
    OracleComp (SignerSpec Bool) (Option Signature × Option Signature) := do
  let l ← liftM ((SignerSpec Bool).query (.inr (b.g,false)))
  let r ← liftM ((SignerSpec Bool).query (.inr (b.g,true)))
  pure (l,r)

theorem askTwo_calls : IsQueryBoundP (askTwo b P) (fun t => t.isRight = true) 2 := by
  simp [askTwo,isQueryBoundP_query_bind_iff]

theorem same_input_and_reply :
    ∃ a c : Entry Bool, ((some a.reply,some c.reply),[a,c]) ∈
      support (challenge P 1 collapsed (askTwo b)) ∧
      a.input = inputOf P W ∧ c.input = a.input ∧ c.raw ≠ a.raw ∧
      a.reply = σ ∧ c.reply = σ := by
  have run : (simulateQ (signer P 1 collapsed) (askTwo b P)).run [] = (do
      let e ← $ᵗ BLSScalar
      let f ← $ᵗ BLSScalar
      pure ((reply P 1 collapsed ((b.g,false),e),reply P 1 collapsed ((b.g,true),f)),
        [((b.g,false),e),((b.g,true),f)])) := by
    simp only [askTwo,simulateQ_bind,simulateQ_spec_query,signer,StateT.run,simulateQ_pure]
    rfl
  refine ⟨row b false,row b true,?_,(input b).symm,rfl,Ne.symm Bool.false_ne_true,rfl,rfl⟩
  rw [challenge,run,map_bind,mem_support_bind_iff]
  refine ⟨1,by simp [support_uniformSample],?_⟩
  rw [map_bind,mem_support_bind_iff]
  refine ⟨1,by simp [support_uniformSample],?_⟩
  simp [reply,successful,entry,both_issue]

end RawAt.Test


end DeviceBinding.SharpDate.Honest.Online
