-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPositions

/-! Every possible rerun has the same three positions. On an eligible
fixed wallet tape all changed answers are locally accepting. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst (fun _ => none)) (augmented p d n hash P)

abbrev Run := RunOut 3 6 Decor

def table (c : Row) : Run :=
  ⟨(A (answers c),answers c),fun i => some (atSlot i)⟩

local notation "F" => table p d n hash cyclic w r

theorem ordered [DecidableEq Address] (c : Row) :
    posRun V B 6 c = pure (F c) := by
  have inj : Function.Injective Q := by
    rw [← respond_key p d n hash cyclic w r (answers c)]
    exact key_injective _ _ _ _ _
  obtain ⟨s,log,_,fresh,cached⟩ := scan_law c Q inj
  rw [posRun_eq,three_scans]
  simp only [simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
    fresh,cached,pure_bind,map_pure]
  apply congrArg pure
  have hi : ∀ i, (V).hashOf i (A (answers c),answers c) = Q i := fun i =>
    (hash_key p d n hash _ _ i).trans (congrFun (respond_key p d n hash cyclic w r _) i)
  have he : (fun i => posIdx s.1.2 ((V).hashOf i (A (answers c),answers c))) =
      fun i => some (atSlot i) := by
    funext i
    rw [log,hi]
    exact index Q inj i
  exact congrArg (RunOut.mk (A (answers c),answers c)) he

theorem frozen [DecidableEq Address] {T}
    (mem : T ∈ support (fixedTape.eagerTable (posRun V B 6))) : T = F := by
  funext c
  have h : T c ∈ support (posRun V B 6 c) := by
    rw [← support_eq_of_evalDistEq (eagerTable_entry V B 6 c),support_map]
    exact ⟨T,mem,rfl⟩
  rw [ordered,support_pure,Set.mem_singleton_iff] at h
  exact h

theorem center (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) (c : Row) :
    accRun V c (F c) = true := by
  have h := ((decision p d n hash x _).mp
    (respond_accepted p d n hash cyclic w r x ready (answers c))).1
  simp only [accRun,StarSetting.accepts,table,goodAt,decide_true,
    Bool.true_and] at h ⊢
  exact h

theorem alternate (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    (i : Fin 3) (c : Row) (y : FieldWord) :
    goodX F (fun i f => f.idx i) (verRun V) i c (atSlot i) y = true := by
  let c' := Function.update c (atSlot i) y
  have ok := center p d n hash cyclic w r x ready c'
  obtain ⟨j,hj,hv⟩ := accRun_hT V F c' ok i
  have eq : j = atSlot i := Option.some.inj hj.symm
  subst j
  have same : c' (atSlot i) = y := Function.update_self _ _ _
  rw [same] at hv
  unfold goodX witness
  rw [ite_eq_left ⟨hj,hv⟩]
  rfl

end HonestRun
end DeviceBinding.SharpDate.Replay
