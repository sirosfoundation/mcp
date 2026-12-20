-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowQualified
import Socket.Credential.ServicePrefix

/-! # The real PS exposure game and the external signature client

The issuer processes ordinary calls first. One separately enrolled
holder then serves a bounded adaptive plan. The independent final nonce
is sampled after all rounds. Histories and both logs are scoring data.
The account of populated cells includes observer calls and three fresh
addresses per attempted show. The three verifier reads reuse those cells. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open TripleAttribution.ByIssuer
open Pair.Service

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N]
    (M : Record) (A : Adv GT N) (a : Plan GT A.St)
    (q₂ : ℕ)
local notation "real" => (fun k => service e base p M k a)
local notation "sim" => mimic e base a (published p) (M 0) (visibleNym p M)
local notation "Q" => Pair.Service.start (U) A J real

/-- The signer receives only the ordinary entitled requests. -/
noncomputable def publicClient (C : Installed) (ctx : VectorKey → Octets)
    (pub : Public) (shown : BLSScalar) (nym : BlsG1) :=
  Pair.Service.send (TripleAttribution.ByIssuer.pair C ctx e) A
    (mimic e base a pub shown nym) q₂

noncomputable def original : ProbComp (History GT A.St × Original N) :=
  Pair.Service.ordinary (I := PS.scheme e (P).base 6) (B := History GT A.St) A (Q) V

noncomputable def retained :
    ProbComp ((History GT A.St × (P).Saved N) × ℕ) :=
  Pair.Service.keep (U) A (Q) q₂

/-- A skipped show has no request nonce. An attempted but refused
show still excludes its nonce. Compare the submitted packet itself,
even if the claimed oracle replies were changed. -/
def Fresh {S : Type} (encode : N → Octets) (h : History GT S) (z : Original N) : Prop :=
  ∀ row ∈ h.2.1, ∀ i, row.1.1 = some i →
    encode z.2.2.1 ≠ (DateComparison.Six.pluginNonce i).val ∧
    ∀ y, row.2.1 = some y → ∀ o, y.1.1 = some o → z.2.2.2.1.1 ≠ o.1

def Capacity {S : Type} (plan : Plan GT S) (r b : ℕ) : Prop :=
  ∀ pk, (plan pk).length ≤ r ∧ reads (plan pk) ≤ b

/-- Each real history is charged at the table just before the new draw. -/
noncomputable def exposureCost :=
  Session.average (Q) fun z =>
    Session.Held.ledger (fee p (PS.publicKey p.bp₂ z.1)) z.2.1.2

noncomputable def signatureCost :=
  Pair.onlineForge J (publicClient e base A a q₂ P R (published p) (M 0) (visibleNym p M))

noncomputable def reports :=
  Pair.Service.localLoss (U) A (Q) q₂

theorem original_law
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => (z.1.1,z.1.2.1)) <$> retained e base p M A a q₂ =ᵈ original e base p M A a :=
  Pair.Service.to_ordinary (U) A (Q) q₂ (fun st n =>
    (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))

omit [SampleableType N] in
theorem start_size (s q₁ r b : ℕ) (ready : (P).Ready M) (capacity : Capacity a r b)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (Q)) :
    CacheSize z.2.2.2.1 (q₁ + b + 3*r) := by
  refine final_size (U) A J real s hs q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hq₁ pk)) _ ?_ hz
  intro k st t sz y hy
  have act := (supported e base p M k a st t ready hy).2.2.2 q₁ sz
  obtain ⟨len,reads⟩ := capacity (PS.publicKey p.bp₂ k)
  exact act.mono (by omega)

theorem separate (ready : (P).Ready M)
    {z} (hz : z ∈ support (original e base p M A a)) :
    z.1.1 = [M] ∧ ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued (U) J z.2.1 m := by
  unfold original Pair.Service.ordinary at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨⟨k,h,st,σ,log⟩,hp,hn⟩ := hz
  erw [mem_support_bind_iff] at hn
  obtain ⟨n,_,ho⟩ := hn
  erw [support_map] at ho
  obtain ⟨r,_,rfl⟩ := ho
  have issued := Pair.Service.issued (U) A J real (z := (k,h,st,σ,log)) hp
  refine ⟨?_,issued⟩
  unfold Pair.Service.start at hp
  erw [mem_support_bind_iff] at hp
  obtain ⟨⟨k',s,t,l⟩,_,hp'⟩ := hp
  erw [support_map] at hp'
  obtain ⟨⟨b,v,cache⟩,hy,hstep⟩ := hp'
  have row := (supported e base p M k' a s t ready hy).1
  cases hstep
  exact row

end DeviceBinding.HonestShows
