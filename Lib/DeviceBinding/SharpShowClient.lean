-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowPrefix

/-! Resume the prover on the same public state and table. The private entitlement ledger is paired with the report by the provider challenger only. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential Honest Honest.Online OracleComp OracleSpec ENNReal
variable {Raw St Nonce Audit : Type}
    (x : BLSScalar) (pol : Policy L Raw)
    [DecidableEq (Hash L N D)] [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw St)
    (real : St → Tagged.State (Hash L N D) → ProbComp (Audit × St × Tagged.State (Hash L N D)))
    (ideal : St → Tagged.State (Hash L N D) → ProbComp (St × Tagged.State (Hash L N D)))
    (encode : Nonce → PluginNonce)
    (P : Config L N D → St → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "I" => resume p x pol client real
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "T" => Blocks.trial Keys I (P p) Settings slots q
local notation "O" => Blocks.original Keys I (P p)



noncomputable def reporter (params : Config L N D) :
    OracleComp (SignerSpec L Raw) (Nonce × Saved L N D k) :=
  Tagged.report client (fun s t => ideal s t >>= fun y =>
    afterClient params hash pm encode P q y.1 y.2) params

local notation "R" => reporter hash pm client ideal encode P q

theorem calls (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    IsQueryBoundP (R p) (fun u => u.isRight = true) s :=
  Tagged.report_calls p client _ s hs

noncomputable def projected :=
  (fun r => (r.1.2,r.1.1.2)) <$> T

noncomputable def scored : ProbComp ((Nonce × Saved L N D k) × Log L Raw) := do
  let z ← Tagged.start p x pol client
  let r ← Prod.snd <$> real z.1 z.2.1
  let v ← afterClient p hash pm encode P q r.1 r.2
  pure (v,z.2.2)

theorem projection :
    projected p hash pm x pol client real encode P q =
      scored p hash pm x pol client real encode P q := by
  simp only [projected,Blocks.trial,map_bind,resume,scored,afterClient,bind_assoc,
    bind_map_left,Functor.map_map]
  refine bind_congr ?_
  rintro ⟨st,σ,log⟩
  refine bind_congr ?_
  rintro ⟨b,v,u⟩
  refine bind_congr ?_
  intro n
  rw [map_eq_bind_pure_comp]
  rfl

theorem reportLaw :
    challenge p x pol R = (do
      let z ← Tagged.start p x pol client
      let r ← ideal z.1 z.2.1
      let v ← afterClient p hash pm encode P q r.1 r.2
      pure (v,z.2.2)) := by
  let f := fun s t => ideal s t >>= fun y => afterClient p hash pm encode P q y.1 y.2
  have E : challenge p x pol R =
      challenge p x pol (Tagged.report client f) := by
    unfold challenge
    have d : R p = Tagged.report client f p := rfl
    rw [d]
  rw [E, Tagged.report_law]
  simp only [f, bind_assoc]

variable (q₁ : ℕ) (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (fee : ℝ≥0∞)
    (cmp : ∀ s t, CacheSize t q₁ → Session.tv (Prod.snd <$> real s t) (ideal s t) ≤ fee)

include hq cmp in
theorem distance :
    Session.tv (projected p hash pm x pol client real encode P q)
      (challenge p x pol R) ≤ fee := by
  rw [projection,scored,reportLaw]
  refine (Session.weighted _ _ _ _ (fun _ => fee) ?_).trans ?_
  · intro z hz
    have sz := Tagged.start_size p x pol client q₁
      ((isQueryBoundP_congr_pred fun u => by rcases u with (_ | _) | _ <;> rfl).mp hq) hz
    exact (Session.postprocess (Prod.snd <$> real z.1 z.2.1) (ideal z.1 z.2.1)
      (fun r => do
        let v ← afterClient p hash pm encode P q r.1 r.2
        pure (v,z.2.2))).trans (cmp _ _ sz)
  · rw [Session.same,zero_add]
    exact Session.average_le _ _ (fun _ _ => le_rfl)

end DeviceBinding.SharpVec.WithPm.Exposure
