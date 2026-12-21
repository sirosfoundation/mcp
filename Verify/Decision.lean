-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Six
import Socket.Credential.WordReader

/-! Eager phase-one verification. The request has no answer tuple.
Words are read before any decision, in the same persistent table. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

abbrev Query (L N D k : ℕ) := PluginNonce × Submission L N D k
abbrev Verifier (L N D k : ℕ) :=
  Query L N D k → StateT (Exposure.Tbl L N D) ProbComp Bool

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k) (x : BLSScalar)
    [DecidableEq (Address L N D)]
noncomputable def answer (q : Query L N D k) (w : Words) : Bool :=
  (setting p q.1 hash pm).accepts (q.2,w) w && keyedCheck p x q.2.packet.points

omit [DecidableEq (Address L N D)] in
theorem answer_iff (q : Query L N D k) (w : Words) :
    answer p hash pm x q w = true ↔ Accepted p q.1 hash pm x (q.2,w) := by
  rw [answer,Bool.and_eq_true,decision]

noncomputable def fetch (q : Query L N D k) : StateT (Exposure.Tbl L N D) ProbComp Words :=
  simulateQ roImpl (WordReader.collect (key p q.1 hash pm q.2))

noncomputable def check : Verifier L N D k := fun q t =>
  (fun z => (answer p hash pm x q z.1,z.2)) <$> (fetch p hash pm q).run t

variable (q : Query L N D k) (t : Exposure.Tbl L N D)
theorem check_run : (check p hash pm x q).run t =
    (fun z => (answer p hash pm x q z.1,z.2)) <$> (fetch p hash pm q).run t := rfl

theorem check_support (z : Bool × Exposure.Tbl L N D)
    (hz : z ∈ support ((check p hash pm x q).run t)) :
    ∃ w : Words, (z.1 = true ↔ Accepted p q.1 hash pm x (q.2,w)) ∧
      (∀ i, z.2 (key p q.1 hash pm q.2 i) = some (w i)) ∧
      (∀ k a, t k = some a → z.2 k = some a) ∧
      (check p hash pm x q).run z.2 = pure z := by
  rw [check_run,support_map] at hz
  obtain ⟨⟨w,c⟩,draw,rfl⟩ := hz
  obtain ⟨cells,old⟩ := WordReader.collect_run_support (key p q.1 hash pm q.2) t draw
  refine ⟨w,answer_iff p hash pm x q w,cells,old,?_⟩
  dsimp only
  rw [check_run,fetch,WordReader.collect_run_cached _ c w cells,map_pure]

theorem check_size (b : ℕ) (size : CacheSize t b) (z : Bool × Exposure.Tbl L N D)
    (hz : z ∈ support ((check p hash pm x q).run t)) : CacheSize z.2 (b+4) := by
  rw [check_run,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact roImpl_size _ 4 b t (WordReader.calls (key p q.1 hash pm q.2)) size y hy

/-- An explicitly rejected typed packet for every key. -/
def negative (q : Query L N D k) : Query L N D k :=
  (q.1,{q.2 with packet := {q.2.packet with points :=
    {q.2.packet.points with A := 0, B := p.bases.issuerBase}}})

omit [DecidableEq (Address L N D)] in
theorem negative_answer (w : Words) :
    answer p hash pm x (negative p q) w = false := by
  simp [negative,answer,keyedCheck,smul_zero]
  exact fun _ h _ _ => h

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
