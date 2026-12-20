-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeFrozen
import DeviceBinding.SharpBridgeProgram

/-! Private randomness drawn before any query is shared by all reruns.
Here each continuation has no further private draws. Earlier, repeated
and fresh oracle reads are still part of the actual positional run. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem lifted {A : Type} (prior : Honest.Table)
    (P : OracleComp (ProverSpec Address FieldWord) A)
    (h : IsQueryBoundP P (fun t => t.isLeft = true) 0) :
    IsQueryBoundP (liftProver (simulateQ (cacheFirst prior) P))
      (fun t => t.isLeft = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [liftProver]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with j | a
    · simp at h
    · cases e : prior a with
      | none =>
        simp only [liftProver,simulateQ_bind,simulateQ_spec_query,cacheFirst,e,liftImpl]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨by simp,fun u => ih u (h.2 u)⟩
      | some x =>
        simp only [liftProver,simulateQ_bind,simulateQ_spec_query,cacheFirst,e,pure_bind]
        exact ih x (h.2 x)

variable [DecidableEq Address]

private theorem deterministic {A : Type} (c : Fin 9 → FieldWord)
    (P : OracleComp (VSpec Address FieldWord) A)
    (h : IsQueryBoundP P (fun t => t.isLeft = true) 0) (s : FState Address FieldWord) :
    ∃ z, (simulateQ (fusedImpl c) P).run s = pure z := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure a => exact ⟨(a,s),by simp⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with j | a
    · simp at h
    · rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
      cases he : s.1.1 a with
      | none =>
        rw [fusedImpl_inr_run_none c a s he,pure_bind]
        exact ih _ (h.2 _) _
      | some v =>
        rw [fusedImpl_inr_run_some c a s he,pure_bind]
        exact ih _ (h.2 _) _

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (prior : Honest.Table)
local notation "V" => Replay.setting p d n hash

private noncomputable def position (P : Replay.Prover) (c : Fin 9 → FieldWord) :=
  posRun V (simulateQ (cacheFirst prior) (Replay.augmented p d n hash P)) 6 c

local notation "row" => position p d n hash prior

private theorem fixed_row (P : Replay.Prover)
    (h : IsQueryBoundP P (fun t => t.isLeft = true) 0) (c : Fin 9 → FieldWord) :
    ∃ z, row P c = pure z := by
  have ha : IsQueryBoundP (Replay.augmented p d n hash P) (fun t => t.isLeft = true) 0 := by
    refine isQueryBoundP_bind (m := 0) h ?_
    intro o _
    simp [WordReader.collect,WordReader.ask,seqFin,isQueryBoundP_query_bind_iff]
  have hv : IsQueryBoundP (proveVerify V
      (simulateQ (cacheFirst prior) (Replay.augmented p d n hash P)))
      (fun t => t.isLeft = true) 0 := by
    refine isQueryBoundP_bind (m := 0) (lifted prior _ ha) ?_
    intro o _
    simp [seqFin,isQueryBoundP_query_bind_iff]
  rw [position,posRun_eq]
  obtain ⟨z,hz⟩ := deterministic c _ hv ((∅,[]),0)
  rw [hz,map_pure]
  exact ⟨_,rfl⟩

variable {T : Type} (draw : ProbComp T) (f : T → Replay.Prover)

private theorem position_sample (c : Fin 9 → FieldWord) :
    row (sample draw f) c = (draw >>= fun t => row (f t) c) := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp [sample]
  | query_bind j k ih =>
    have head : sample (liftM (unifSpec.query j) >>= k) f =
        (liftM ((ProverSpec Address FieldWord).query (.inl j)) >>= fun u => sample (k u) f) := by
      change ((liftComp (liftM (unifSpec.query j) >>= k) (ProverSpec Address FieldWord)) >>= f) = _
      rw [liftComp_bind,bind_assoc,liftComp_query]
      rfl
    rw [head,bind_assoc]
    simp only [position,posRun_eq,proveVerify,liftProver,Replay.augmented,Decoration.append,
      bind_assoc,simulateQ_bind,simulateQ_spec_query,cacheFirst,liftImpl,StateT.run_bind,
      map_bind] at ih ⊢
    rw [fusedImpl_inl_run (H := Address) c j ((∅,[]),0),bind_map_left]
    exact bind_congr ih

theorem sample_replay (h : ∀ t, IsQueryBoundP (f t) (fun u => u.isLeft = true) 0) :
    Replay.trial p d n hash prior (sample draw f) 3 =ᵈ
      (draw >>= fun t => Replay.trial p d n hash prior (f t) 3) := by
  choose F hf using fun t c => fixed_row p d n hash prior (f t) (h t) c
  have joint : row (sample draw f) = fun c => (fun t => F t c) <$> draw := by
    funext c
    rw [position_sample]
    simp only [hf,bind_pure_comp]
  have each (t : T) : row (f t) = fun c => pure (F t c) := funext (hf t)
  have law := Frozen.attempt draw F (Trace.algorithm V Replay.slots 6)
  rw [← joint] at law
  simp only [← each] at law
  simp only [Replay.trial,← map_bind]
  exact law.map _

theorem random_replay (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) :
    Replay.trial p d n hash prior (random p d n hash cyclic w dummy) 3 =ᵈ
      (Honest.draws d >>= fun t =>
        Replay.trial p d n hash prior (fixed p d n hash cyclic w dummy t) 3) := by
  apply sample_replay
  intro t
  unfold fixed
  split
  · simp [Replay.threeCalls,WordReader.collect,WordReader.ask,seqFin,isQueryBoundP_query_bind_iff]
  · simp

end DeviceBinding.SharpDate.Bridge
