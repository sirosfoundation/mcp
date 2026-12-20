-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixService

/-! The keyed reporter takes a public configuration, a public scheduling strategy and the final prover. It has neither signing state nor an honest wallet input. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
variable [DecidableEq (Address L N D)] {n : ℕ} {S T : Type}
    [SampleableType T] (a : Schedule L N D k n Raw S)
    (encode : T → PluginNonce)
    (P : Config L N D → S → T →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)
local notation "Ch" => channel p pm pol
local notation "ReadyRun" => execute p hash pm cyclic x pol a
local notation "J" => (game p pm pol a)
local notation "Stop" => (fun z : (Ch).End (Memory n S) =>
  afterClient p hash pm encode P q (Memory.publicState (Prod.fst z)) (Prod.fst (Prod.snd z)))
local notation "Pub" => publicShow p hash pm cyclic pol
local notation "Plan" => plan p pm pol a

noncomputable def reporter : OracleComp (SignerSpec L Raw) (T × Saved L N D k) :=
  client grant Pub Stop Plan

theorem call_bound :
    IsQueryBoundP (reporter p hash pm cyclic pol a encode P q) (fun u => u.isRight = true)
      (a.cap.issues + a.cap.corruptions) :=
  calls _ _ _ _ _ _ (Port.checked (J).steps
    (Port.start (Ch) n (J).first (fun _ => none) a.cap)).2

noncomputable def fee :=
  (a.cap.corruptions : ℝ≥0∞) * (1 / blsOrder) + before p hash pm cyclic x pol a
local notation "Mapped" => (fun z : (T × Saved L N D k) × Ledger L Raw =>
  (Prod.fst z,inputs (successful p x pol (Prod.snd z))))
local notation "Client" => reporter p hash pm cyclic pol a encode P q
noncomputable def sent :=
  (fun z => (z.1,inputs z.2)) <$> (Honest.Online.challenge p x pol (fun _ => Client))
noncomputable def scored := (ReadyRun) >>= fun z =>
  (fun b => (b,targets pol (MultiUser.entitled z.2))) <$> Stop z.1

noncomputable local instance : Inhabited Signature := ⟨(0,0)⟩
theorem comparison (setup : Setup p x) :
    Session.tv (sent p hash pm cyclic x pol a encode P q)
      (scored p hash pm cyclic x pol a encode P q) ≤ fee p hash pm cyclic x pol a := by
  have E := projection p x pol grant Pub Stop Plan [] [] rfl
  have H := (world p hash pm cyclic x pol setup).publicComparison J 0
    ⟨[],le_rfl,fun _ h => by contradiction⟩ (fun z => pending (coin p x pol z)) grant
    (1 / blsOrder) (splitLaw p pm x pol setup) (refusal p pm pol)
    (fun z l => (fun w => (w,targets pol l)) <$> Stop z)
  unfold sent Honest.Online.challenge
  rw [Functor.map_map]
  change Session.tv ((Mapped) <$> (simulateQ (signer p x pol) Client).run []) _ ≤ _
  unfold reporter
  rw [E]
  exact H

end DeviceBinding.SharpVec.WithPm.Mixed
