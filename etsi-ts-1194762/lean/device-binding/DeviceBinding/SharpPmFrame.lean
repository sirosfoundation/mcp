-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmSetting
import DeviceBinding.DatePmFamily

/-! The holder credential, native range and pseudonym readers use
one committed vector. The field representation is the signing input.
The nonzero seed guard is an admission condition on records. -/

namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential.Blocks
local notation "O" => Submission L N D k

def admits (M : Fin L → BLSScalar) : Prop :=
  ∀ j, M (p.layout.pos (pm.positions j)) ≠ 0

def frame : Credential.Frame (scheme p) BlsG1 BLSScalar O 2 where
  pg := p.bases.pg
  enc := id
  admits := admits p pm
  pkOf _ := p.issuer
  context _ := ()
  commitments o := List.ofFn o.packet.points.commitments
  indices _ := List.ofFn p.layout.pos
  disclosed o := List.ofFn fun i => (p.layout.rev i,o.packet.disclosed i)
  Statement := DatePm.Statements k
  statement i o := DatePm.view p.date pm (input p n hash o) i
  meaning := DatePm.interpretations p.date pm p.bases.pg
  wire := Fin.cases (fun _ => p.date.wire) (fun _ _ => pm.wire)

local notation "X" => (frame p n hash pm)

def credential : Core (X) (Replay.CredentialEvidence L N) :=
  Replay.block p n hash (X) Submission.packet
    ⟨rfl,fun _ => rfl,fun _ => rfl,by
      intro o
      change (List.ofFn (fun i => (p.layout.rev i,o.packet.disclosed i))).map _ = _
      rw [List.map_ofFn]
      rfl,fun _ => rfl⟩

def family : Family (X) (DatePm.PairProof k) :=
  attach (X) (DatePm.certificate p.date pm p.bases.pg)
    (fun o => (input p n hash o,o.packet.date,o.proof)) (fun _ _ => rfl)

theorem wired (o : O) : (X).Wired o := by
  intro i
  fin_cases i
  · exact p.date.wired p.bases.pg ((input p n hash o).date p.date)
      o.packet.points.commitments rfl
  · exact pm.wired ((input p n hash o).pm pm) o.packet.points.commitments rfl

theorem policy (o : O) (M : Fin L → BLSScalar) (h : admits p pm M) :
    (X).Linked M o := by
  intro i
  fin_cases i
  · change ([p.date.position.val].filterMap fun j =>
      ((List.ofFn p.layout.pos)[j]?).map fun r => M r).length = 1
    simp [List.getElem?_ofFn,p.date.position.isLt]
  · change pm.meaning.iss ((input p n hash o).pm pm)
      ((List.ofFn fun i => (pm.positions i).val).filterMap fun b =>
        ((List.ofFn p.layout.pos)[b]?).map fun j => M j)
    rw [DatePm.lookup_values p.layout.pos pm.positions M]
    refine ⟨List.length_ofFn,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact h j

local notation "V" => (setting p n hash pm)
def auth (b : ∀ i, Proofs L N k i) : Replay.CredentialEvidence L N :=
  (((prev b) 0).1,((prev b) 1).1)
def siblings (b : ∀ i, Proofs L N k i) : DatePm.PairProof k :=
  (((prev b) 2).1,(b 0).1)

theorem credentials (o : Out L N D k) (b : ∀ i, Proofs L N k i)
    (pairs : CompatPairs (V) slots o b) :
    (credential p n hash pm).evidence o.1 (auth b) ∧
    (family p n hash pm).evidence o.1 (siblings b) := by
  obtain ⟨a,h⟩ := project p n hash pm o b pairs
  obtain ⟨c,_,d⟩ := Replay.factor p n hash (tail o) (prev b) a
  exact ⟨c,d,h⟩

end DeviceBinding.SharpVec.WithPm
