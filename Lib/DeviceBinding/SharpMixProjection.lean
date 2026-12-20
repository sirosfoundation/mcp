-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixPort
import DeviceBinding.SharpMixClient

/-! Project the chronological list of authenticated inputs, retaining refusals as signing attempts and appending only successful rows. -/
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

open MultiUser.Tree
def targets (l : List (Item L Raw)) : List (Honest.Input L) :=
  l.reverse.map fun m => (m.2.1,pol.encode ∘ m.2.2)
theorem next (m : Item L Raw) (d : BLSScalar) (l : List (Item L Raw)) (history : Ledger L Raw)
    (h : inputs (successful p x pol history) = targets pol l) :
    inputs (successful p x pol (history ++ [(m.2,d)])) =
      targets pol (record m (coin p x pol m d) l) := by
  rw [appended,← exactRow p x pol m d]
  unfold inputs at h ⊢
  rw [List.map_append,h,coin]
  cases reply p x pol (m.2,d) <;> simp [record,targets,pack]

variable {n : ℕ} {Q Y A B : Type} (decision : Item L Raw → ProbComp Bool)
    (mock : Item L Raw → Q → ProbComp Y) (finish : A → ProbComp B)
local notation "EndF" => (fun a l => (fun x => (x,targets pol l)) <$> finish a)

theorem projection {a : Fin n → Option (Item L Raw)}
    (z : MultiUser.Tree n (Item L Raw) Signature Q Y A a)
    (l : List (Item L Raw)) (history : Ledger L Raw)
    (h : inputs (successful p x pol history) = targets pol l) :
    (fun z => (z.1,inputs (successful p x pol z.2))) <$>
      (simulateQ (signer p x pol) (client decision mock finish z)).run history =
      delayed (sign p x pol) decision mock EndF z l := by
  induction z generalizing l history with
  | done a => rw [client,delayed,signer_lift,Functor.map_map]; simp only [h]
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,signer_lift,bind_map_left,map_bind]
    exact bind_congr fun x => ih x l history h
  | enroll _ _ _ _ _ ih jh =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,signer_lift,bind_map_left,map_bind]
    apply bind_congr
    intro b
    cases b
    · exact jh l history h
    · exact ih l history h
  | issue m k ih =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    simp only [signer,publicStep,StateT.run,bind_assoc,pure_bind,sign,bind_map_left,map_bind]
    apply bind_congr
    intro d
    exact ih _ _ _ (next p x pol m d l history h)
  | reveal i m hv fallback k ih =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    simp only [signer,publicStep,StateT.run,bind_assoc,pure_bind,sign,bind_map_left,map_bind,coin]
    apply bind_congr
    intro d
    have H := next p x pol m d l history h
    unfold coin at H
    cases E : reply p x pol (m.2,d) with
    | none =>
      rw [E] at H
      have F := signer_lift p x pol (finish fallback) (history ++ [(m.2,d)])
      unfold StateT.run at F
      rw [F,Functor.map_map]
      simp only [H]; rfl
    | some r =>
      rw [E] at H
      exact ih r _ _ H

end DeviceBinding.SharpVec.WithPm.Mixed
