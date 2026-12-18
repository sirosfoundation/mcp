-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyIssuerRow
import DeviceBinding.SharpReplayIssuerRow
import DeviceBinding.SharpReplayRowPositive
import DeviceBinding.SharpProfileCap

/-! The previous DATE address is selected from the installed public
parameters. Only the supported key-one branch needs the old fixed-row
calculation. The issuer, reply and verifier nonce laws stay unfiltered. -/

namespace DeviceBinding.SharpDate.Privacy.IssuerRow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => PairTest.registration b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 old
local notation "M" => Fixture.common b

open ENNReal Session Sampled Keyed.Live
variable [DecidableEq Address] (word : FieldWord)
local notation "S" => scope b hash old word
local notation "I" => PairTest.first b
local notation "P" => Registration.parameters R 1
local notation "Draw" => (pure () : ProbComp Unit)
local notation "Regs" => (fun _ : Unit => PairTest.registration b)

private theorem local_prior {Raw : Type} (reg : Registration Raw) (i : Inputs Raw)
    (k : BLSScalarˣ) (request : Parameters → Request) (rule : Digest)
    (nonces : Parameters → ProbComp PluginNonce) (f g : Parameters → Honest.Table)
    (e : f (reg.parameters k) = g (reg.parameters k)) :
    realAt ⟨request,rule,nonces,f⟩ reg i k = realAt ⟨request,rule,nonces,g⟩ reg i k := by
  have same : fromTrial ⟨request,rule,nonces,f⟩ reg k =
      fromTrial ⟨request,rule,nonces,g⟩ reg k := by
    funext z
    simp only [fromTrial,publish,e]
  simp only [realAt,same,Registration.atKey,plan,e]

theorem one_law :
    realAt S R I 1 = realAt (Row.scope b hash old word) R I 1 := by
  unfold scope Row.scope PairTest.common
  exact local_prior _ _ _ _ _ _ _ _ (cache_one b hash old word)

private theorem sampled_of_key {Raw : Type} (reg : Registration Raw) (i : Inputs Raw)
    (s t : Scope) (p : Parameters) (n : PluginNonce) (h : s.hash = t.hash)
    (law : realAt s reg i 1 = realAt t reg i 1)
    (earlier : ∃ z ∈ support (realAt t reg i 1), z.params = p ∧
      z.outcome.1 = some n ∧ Exact.detected t z) :
    ∃ z ∈ support (real s reg i), z.params = p ∧
      z.outcome.1 = some n ∧ Exact.detected s z := by
  obtain ⟨z,hz,hp,hn,hit⟩ := earlier
  refine ⟨z,?_,hp,hn,?_⟩
  · rw [real_law,mem_support_bind_iff]
    refine ⟨1,Branch.key_support 1,?_⟩
    rw [law]
    exact hz
  · rw [Exact.detected,h]
    exact hit

theorem sampled_supported :
    ∃ z ∈ support (real S R I), z.params = Fixture.sharp b ∧
      z.outcome.1 = some N ∧ Exact.detected S z := by
  have lhs : (S).hash = hash := rfl
  have rhs : (Row.scope b hash old word).hash = hash := rfl
  exact sampled_of_key R I S (Row.scope b hash old word) (Fixture.sharp b) N (lhs.trans rhs.symm)
    (one_law b hash old word) (Row.one_supported b hash old word)

theorem live_positive :
    0 < Pr{let z ← (R).sampled ((R).replayHolder (plan S I))}[Touched R (plan S I) z] := by
  have ok : ∀ p, (R).Installed p → good S R I p :=
    fun p hp => (PairTest.covered b hash Row.nonce (S).prior p hp).1
  rw [← contact_tv S R I ok,(Exact.one_show S R I ok).exact_tv]
  obtain ⟨z,hz,_,_,hit⟩ := sampled_supported b hash old word
  exact (prEvent_pos_iff _ _).mpr ⟨z,hz,hit⟩

theorem capped_positive :
    0 < Pr{let z ← Profile.Capped.play Draw Regs S I}[Profile.touched S I z] := by
  have ok : Profile.admitted Regs S I :=
    fun _ p hp => (PairTest.covered b hash Row.nonce (S).prior p hp).1
  rw [(Profile.Capped.clip_law Draw Regs S I ok).prEvent_eq,prEvent_map,
    Profile.live,Keyed.Sample.Setup.joint,pure_bind,prEvent_map]
  exact live_positive b hash old word

theorem average_positive :
    0 < average ($ᵗ FieldWord) (fun u =>
      Pr{let z ← Profile.Capped.play Draw Regs (scope b hash old u) I}[
        Profile.touched (scope b hash old u) I z]) := by
  let : MeasurableSpace FieldWord := ⊤
  rw [average,lintegral_evalDist_eq_tsum]
  refine lt_of_lt_of_le ?_ (le_tsum _ (0 : FieldWord))
  refine ENNReal.mul_pos ?_ (ne_of_gt (capped_positive b hash old 0))
  exact ne_of_gt ((prEvent_pos_iff _ _).mpr ⟨_,mem_support_uniformSample _,rfl⟩)

end DeviceBinding.SharpDate.Privacy.IssuerRow
