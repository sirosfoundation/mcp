-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixGame
import DeviceBinding.SharpMixReporter

/-! The keyed scoring event factors through the actual chronological list of holder and vector pairs. No agreement on issuer randomness is needed. -/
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
local notation "I" => startGame p hash pm cyclic x pol a
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "RunT" => retained p hash pm cyclic x pol a encode P q
local notation "Orig" => original p hash pm cyclic x pol a encode P
local notation "Client" => reporter p hash pm cyclic pol a encode P q

theorem project :
    (fun r => (r.1.2,inputs r.1.1.2)) <$> RunT = scored p hash pm cyclic x pol a encode P q := by
  simp only [retained,Blocks.trial,map_bind,startGame,scored,afterClient,
    bind_map_left,Functor.map_map,rowLaw]

def win (_pol : Policy L Raw) (z : (T × Saved L N D k) × List (Honest.Input L)) : Prop :=
  ∃ l : Log L Raw, inputs l = z.2 ∧ ProviderWin p hash pm x encode (z.1,l)

omit [DecidableEq (Address L N D)] [SampleableType T] in
theorem win_iff (z : (T × Saved L N D k) × Log L Raw) :
    win p hash pm x encode pol (z.1,inputs z.2) ↔ ProviderWin p hash pm x encode z := by
  refine ⟨?_,fun h => ⟨z.2,rfl,h⟩⟩
  rintro ⟨l,h,hwin⟩
  simp only [ProviderWin,Residual,Frame.HolderFresh] at hwin ⊢
  have E : l.map (fun a => (subject a, (frame p (encode z.1.1) hash pm).enc ∘ values a)) =
      z.2.map (fun a => (subject a, (frame p (encode z.1.1) hash pm).enc ∘ values a)) := h
  erw [← E]; exact hwin

end DeviceBinding.SharpVec.WithPm.Mixed
