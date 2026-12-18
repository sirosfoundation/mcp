-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestPriorCost
import DeviceBinding.SharpReplayBudget
import DeviceBinding.SharpReplayRows
import DeviceBinding.SharpReplayProvenance

/-! The three reads have fixed positions for a fixed wallet tape, though
not necessarily in role order. The live answer at a prefilled role remains
the stored word, irrespective of the hidden positional verifier answer. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

section Scans
variable [DecidableEq Address]
private def Sync (s t : State) : Prop :=
  s.1.2 = t.1.2 ∧ ∀ j, s.1.1 j = none ↔ t.1.1 j = none

private theorem sync_step (a : Address) (prior : Honest.Table) (c e : Row)
    {s t : State} (h : Sync s t) {u v : FieldWord × State}
    (hu : u ∈ support ((simulateQ (fusedImpl c)
      (simulateQ liftImpl (cacheFirst prior (.inr a)))).run s))
    (hv : v ∈ support ((simulateQ (fusedImpl e)
      (simulateQ liftImpl (cacheFirst prior (.inr a)))).run t)) : Sync u.2 v.2 := by
  cases old : prior a with
  | some _ =>
    simp only [cacheFirst,old,simulateQ_pure,StateT.run_pure,support_pure,
      Set.mem_singleton_iff] at hu hv
    rw [hu,hv]
    exact h
  | none =>
    simp only [cacheFirst,old,simulateQ_spec_query,liftImpl] at hu hv
    cases l : s.1.1 ((),a) with
    | none =>
      have r := (h.2 _).mp l
      rw [fusedImpl_inr_run_none c _ s l,support_pure,Set.mem_singleton_iff] at hu
      rw [fusedImpl_inr_run_none e _ t r,support_pure,Set.mem_singleton_iff] at hv
      rw [hu,hv]
      refine ⟨congrArg (· ++ [((),a)]) h.1,?_⟩
      intro j
      dsimp only
      by_cases eq : j = ((),a)
      · subst j
        simp
      · rw [QueryCache.cacheQuery_of_ne _ _ eq, QueryCache.cacheQuery_of_ne _ _ eq]
        exact h.2 j
    | some x =>
      obtain ⟨y,r⟩ := Option.ne_none_iff_exists'.mp
        (mt (h.2 _).mpr (show s.1.1 ((),a) ≠ none by simp [l]))
      rw [fusedImpl_inr_run_some c _ s l,support_pure,Set.mem_singleton_iff] at hu
      rw [fusedImpl_inr_run_some e _ t r,support_pure,Set.mem_singleton_iff] at hv
      rw [hu,hv]
      exact h

private theorem sync_part (k : Fin 3 → Address) (prior : Honest.Table) (c e : Row)
    {s t : State} (h : Sync s t) {u v : Words × State}
    (hu : u ∈ support ((simulateQ (fusedImpl c) (part k prior)).run s))
    (hv : v ∈ support ((simulateQ (fusedImpl e) (part k prior)).run t)) : Sync u.2 v.2 := by
  simp only [part,WordReader.collect,WordReader.ask,seqFin,simulateQ_bind,
    simulateQ_spec_query,simulateQ_pure,StateT.run_bind,StateT.run_pure,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hu hv
  obtain ⟨_,ha,_,⟨_,hb,_,⟨_,hc,_,rfl,rfl⟩,rfl⟩,rfl⟩ := hu
  obtain ⟨_,hd,_,⟨_,he,_,⟨_,hf,_,rfl,rfl⟩,rfl⟩,rfl⟩ := hv
  exact sync_step (k 2) prior c e (sync_step (k 1) prior c e
    (sync_step (k 0) prior c e h ha hd) hb he) hc hf

end Scans

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (prior : Honest.Table)
local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst prior) (augmented p d n hash P)
local notation "tab" => fixedTape.eagerTable (posRun V B 6)

private theorem log_fixed (c e : Row) {u v}
    (hu : u ∈ support ((simulateQ (fusedImpl c) (proveVerify V B)).run ((∅,[]),0)))
    (hv : v ∈ support ((simulateQ (fusedImpl e) (proveVerify V B)).run ((∅,[]),0))) :
    u.2.1.2 = v.2.1.2 := by
  rw [prior_scans, ← collect_scan] at hu hv
  simp only [simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hu hv
  obtain ⟨_,ha,_,hb,_,hc,rfl⟩ := hu
  obtain ⟨_,hd,_,he,_,hf,rfl⟩ := hv
  have begin : Sync ((∅,[]),0) ((∅,[]),0) := ⟨rfl,fun _ => Iff.rfl⟩
  exact (sync_part Q (fun _ => none) c e (sync_part Q prior c e
    (sync_part Q prior c e begin ha hd) hb he) hc hf).1

theorem occupied_rows {F : Row → Run} (hF : F ∈ support tab) :
    ∃ loc : Fin 3 → Fin 9, Function.Injective loc ∧
      ∀ c : Row, (F c).out.1 = A (F c).out.2 ∧ ∀ i,
        (F c).idx i = some (loc i) ∧
        (F c).out.2 i = (prior (Q i)).getD (c (loc i)) := by
  have budget := three_budget p d n hash cyclic w r
  have each (c : Row) : F c ∈ support (posRun V B 6 c) := by
    rw [← support_eq_of_evalDistEq (eagerTable_entry V B 6 c),support_map]
    exact ⟨F,hF,rfl⟩
  have act (c : Row) : (F c).out.1 = A (F c).out.2 := by
    obtain ⟨u,hu,eq⟩ := row_supported V slots 6 B hF c
    obtain ⟨a,ha⟩ := fixed_original p d n hash cyclic w r prior hu
    rw [← eq,ha]
  have addr (c : Row) (i : Fin 3) : (V).hashOf i (F c).out = Q i := by
    rw [hash_key,act c,respond_key]
  have begin := run_log p d n hash prior P 3 budget 0 (each 0)
  obtain ⟨z,hz,hzout,_⟩ := begin
  have all := runOut_idx V B (cached_calls p d n hash prior P 3 budget) 0 hz
  choose loc lt pos atval actual using all
  rw [hzout] at pos
  have inj : Function.Injective Q := by
    rw [← respond_key p d n hash cyclic w r (F 0).out.2]
    exact key_injective _ _ _ _ _
  refine ⟨loc,?_,?_⟩
  · intro i j e
    apply inj
    have ai := atval i
    have aj := atval j
    have out : z.1.1 = (F 0).out := congrArg RunOut.out hzout
    rw [out,addr] at ai aj
    have ee : z.2.1.2[(loc i).val]'(lt i) = z.2.1.2[(loc j).val]'(lt j) := by simp [e]
    exact congrArg Prod.snd (ai.symm.trans (ee.trans aj))
  intro c
  refine ⟨act c,?_⟩
  have coords (i : Fin 3) : (F c).idx i = some (loc i) := by
    obtain ⟨y,hy,hyout,_⟩ := run_log p d n hash prior P 3 budget c (each c)
    have same := log_fixed p d n hash cyclic w r prior c 0 hy hz
    have pc := (congrArg (fun u : Run => u.idx i) hyout).symm
    have pz := (congrArg (fun u : Run => u.idx i) hzout).symm
    have yc : y.1.1 = (F c).out := congrArg RunOut.out hyout
    have zc : z.1.1 = (F 0).out := congrArg RunOut.out hzout
    refine pc.trans (Eq.trans ?_ (pz.symm.trans (pos i)))
    change posIdx y.2.1.2 ((V).hashOf i y.1.1) = posIdx z.2.1.2 ((V).hashOf i z.1.1)
    rw [same,yc,zc,addr,addr]
  have witness : Trace.recover c (F c) ∈ support
      ((fun z => z.1.1) <$> full p d n hash prior P 3) := by
    rw [full,support_eq_of_evalDistEq (Trace.first_law V slots 6 B),mem_support_bind_iff]
    exact ⟨c,by simp [support_uniformSample],by rw [support_map]; exact ⟨_,each c,rfl⟩⟩
  rw [support_map] at witness
  obtain ⟨u,hu,he⟩ := witness
  have obs : Trace.fromLive prior V u.1.1 ∈ support
      ((fun y => (y,y.2)) <$> original p d n hash prior P) := by
    rw [← support_eq_of_evalDistEq (full_law p d n hash prior P 3 budget),support_map]
    exact ⟨u,hu,rfl⟩
  dsimp only at he
  rw [he,support_map] at obs
  obtain ⟨o,_,eo⟩ := obs
  have left := congrArg Prod.snd (congrArg Prod.fst eo)
  have proj := (congrArg Prod.snd eo).symm.trans left
  intro i
  refine ⟨coords i,?_⟩
  simpa only [Trace.fromLive,Trace.adjust,Trace.recover,addr,coords,
    Option.map_some,Option.getD_some] using (congrFun proj i).symm

end DeviceBinding.SharpDate.Replay.HonestRun
