-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestPointGame

/-! Raw attribution at one enrolled holder point. The policy need be
injective only on successful encodings of values admissible at that
point. This identifies the raw record, leaving duplicate successful
rows in their original order. Equality to a particular signing response
is a separate question, decided by equality of the signing exponents. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

namespace RawAt

variable {Raw Out : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

def InjectiveAt (pk : BlsG1) : Prop :=
  ∀ m n v, policy.admits m pk = true → policy.admits n pk = true →
    policy.encode m = some v → policy.encode n = some v → m = n

theorem raw_of_request {u : Input} (inj : InjectiveAt policy u.1)
    {m n : Raw} (hm : request policy m u.1 = some u) (hn : request policy n u.1 = some u) :
    m = n := by
  obtain ⟨am,_,_,em⟩ := (request_iff _ _ _ _).mp hm
  obtain ⟨an,_,_,en⟩ := (request_iff _ _ _ _).mp hn
  exact inj m n u.2 am an em en

theorem logged_request {a : Entry Raw} (ok : Logged p x policy a.raw a.input.1 a) :
    request policy a.raw a.input.1 = some a.input := by
  obtain ⟨_,_,_,admit,nz,_,enc,_⟩ := ok
  exact (request_iff _ _ _ _).mpr ⟨admit,nz,rfl,enc⟩

theorem selected_raw {u : Input} (inj : InjectiveAt policy u.1)
    {a : Entry Raw} (ok : Logged p x policy a.raw a.input.1 a) (hit : a.input = u) (m : Raw) :
    request policy m u.1 = some u ↔ m = a.raw := by
  subst u
  have req := logged_request p x policy ok
  exact ⟨fun hm => raw_of_request policy inj hm req,fun eq => eq.symm ▸ req⟩

variable (w : Credential)
local notation "U" => inputOf p w
local notation "σ" => (w.tag,w.exponent)

/-- Re-evaluating the deterministic signing equation at the exponent
in a valid supplied authentication. No provenance follows from this. -/
theorem valid_reply (valid : Issued p w x) :
    sign p x U w.exponent = some σ := by
  have point : signedPoint p U ≠ 0 := (projected_valid p x w valid).2.2.2.1
  have eq : (x + w.exponent) • w.tag = signedPoint p U := valid.signature
  rw [sign,ite_eq_right (not_or.mpr ⟨valid.factor,point⟩),← eq,inv_smul_smul₀ valid.factor]

theorem same_reply (valid : Issued p w x)
    {a : Entry Raw} (ok : Logged p x policy a.raw a.input.1 a) (hit : a.input = U) :
    a.reply = σ ↔ a.reply.2 = w.exponent := by
  refine ⟨fun h => congrArg Prod.snd h,fun exp => ?_⟩
  have hs := ok.2.2.2.2.2.2.2.1
  rw [hit,exp] at hs
  exact Option.some.inj (hs.symm.trans (valid_reply p x w valid))

variable (log : Log Raw)

theorem matching_rows (valid : Issued p w x)
    (inj : InjectiveAt policy (U).1) (all : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    {a : Entry Raw} (selected : a ∈ log) (hit : a.input = U) :
    (∀ m, request policy m (U).1 = some U ↔ m = a.raw) ∧
    ∀ b ∈ log, b.input = U →
      b.raw = a.raw ∧ (b.reply = σ ↔ b.reply.2 = w.exponent) := by
  have raw := selected_raw p x policy inj (all a selected) hit
  refine ⟨raw,fun b hb same => ?_⟩
  have req := logged_request p x policy (all b hb)
  rw [same] at req
  exact ⟨(raw b.raw).mp req,same_reply p x policy w valid (all b hb) same⟩

theorem fresh_iff (inj : InjectiveAt policy (U).1)
    (all : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (m : Raw) (req : request policy m (U).1 = some U) :
    FreshPair p w log ↔ ¬ ∃ a ∈ log, a.input.1 = (U).1 ∧ a.raw = m := by
  unfold FreshPair inputs
  rw [List.mem_map]
  apply not_congr
  constructor
  · rintro ⟨a,ha,hit⟩
    exact ⟨a,ha,congrArg Prod.fst hit,
      ((selected_raw p x policy inj (all a ha) hit m).mp req).symm⟩
  · rintro ⟨a,ha,point,raw⟩
    have old := logged_request p x policy (all a ha)
    rw [point,raw,req] at old
    exact ⟨a,ha,(Option.some.inj old).symm⟩

theorem challenge_attribution (client : Parameters → OracleComp (SignerSpec Raw) Out)
    {z} (hz : z ∈ support (challenge p x policy client))
    (valid : Issued p w x) (inj : InjectiveAt policy (U).1)
    (seen : U ∈ inputs z.2) :
    ∃ a ∈ z.2, a.input = U ∧
      (∀ m, request policy m (U).1 = some U ↔ m = a.raw) ∧
      ∀ b ∈ z.2, b.input = U →
        b.raw = a.raw ∧ (b.reply = σ ↔ b.reply.2 = w.exponent) := by
  obtain ⟨a,ha,hit⟩ := List.mem_map.mp seen
  exact ⟨a,ha,hit,matching_rows p x policy w z.2 valid inj
    (challenge_logged p x policy client hz) ha hit⟩

end RawAt


end DeviceBinding.SharpDate.Honest.Online
