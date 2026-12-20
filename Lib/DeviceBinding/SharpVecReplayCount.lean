-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayRows

/-! On an eligible fixed tape, only agreement of every positional
word with the public prior permits replay past the centre. The first
prefilled role then exhausts the pool of alternate raw words. -/

namespace DeviceBinding.SharpVec.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
open SharpDate.Replay.HonestRun (until_bad single drained)
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)] (prior : Honest.Table L N D)
local notation "A" => respond p n hash cyclic w r
local notation "P" => threeCalls p n hash cyclic w r
local notation "V" => setting p n hash
local notation "Q" => Honest.queries p n hash cyclic w r
local notation "B" => simulateQ (cacheFirst prior) (augmented p n hash P)
local notation "tab" => fixedTape.eagerTable (posRun V B 6)

local notation "idx" => fun (i : Fin 3) (z : Run L N D) => RunOut.idx z i
local notation "ver" => verRun (q := 6) V

theorem occupied_check (x : BLSScalar) (ready : Honest.Ready p w x) (go : Honest.keep p w r.t r.rho = true)
    {F : Row → Run L N D} (hF : F ∈ support tab) :
    ∃ loc : Fin 3 → Fin 9, Function.Injective loc ∧ ∀ c : Row,
      (accRun V c (F c) = true ↔ ∀ i, (prior (Q i)).getD (c (loc i)) = c (loc i)) ∧
      ∀ i, (F c).idx i = some (loc i) ∧
        ∀ y, goodX F (idx) (ver) i c (loc i) y = true ↔ (prior (Q i)).getD y = y := by
  obtain ⟨loc,inj,rows⟩ := occupied_rows p n hash cyclic w r prior hF
  have honest (c : Row) : (V).accepts (F c).out (F c).out.2 = true := by
    have a := (decision p n hash x _).mp
      (respond_accepted p n hash cyclic w r x ready go (F c).out.2)
    have eq : (F c).out = (A (F c).out.2,(F c).out.2) := Prod.ext (rows c).1 rfl
    have ok := a.1
    rw [← eq] at ok
    exact ok
  have check (c : Row) (i : Fin 3) (y : FieldWord) :
      ver i (F c) y = true ↔ (prior (Q i)).getD (c (loc i)) = y := by
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (honest c)).2 i (List.mem_finRange i)
    have pass := (Bool.and_eq_true_iff.mp ok).1
    rw [verRun,CompactFS.accepts,pass,Bool.true_and,decide_eq_true_iff,
      challenged,((rows c).2 i).2]
  have pos (c : Row) (i : Fin 3) := ((rows c).2 i).1
  refine ⟨loc,inj,fun c => ⟨?_,fun i => ⟨pos c i,?_⟩⟩⟩
  · rw [accRun,(Bool.and_eq_true_iff.mp (honest c)).1,Bool.true_and,List.all_eq_true]
    simp only [pos,goodAt,decide_true,Bool.true_and,List.mem_finRange,forall_true_left]
    exact forall_congr' (fun i => check c i _)
  · intro y
    rw [goodX,witness]
    simp only [pos,true_and,check,Function.update_self]
    split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true]

theorem occupied_count (x : BLSScalar) (ready : Honest.Ready p w x) (go : Honest.keep p w r.t r.rho = true)
    (pivot : Fin 3) (hit : prior (Q pivot) ≠ none)
    (before : ∀ i, i < pivot → prior (Q i) = none)
    {F : Row → Run L N D} (hF : F ∈ support tab) (c : Row)
    (pass : accRun V c (F c) = true) {z}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted F)
      (untilFail (roundAt (idx) (ver) c (F c)))).run 1)) :
    z.2 = Fintype.card FieldWord + pivot.val := by
  obtain ⟨loc,_,checks⟩ := occupied_check p n hash cyclic w r prior x ready go hF
  obtain ⟨gate,step⟩ := checks c
  have card : 1 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  suffices z.2 + 1 = 1 + pivot.val + Fintype.card FieldWord by omega
  refine until_bad F (Fintype.card FieldWord) _ pivot ?_ ?_ 1 z hz
  · intro i hi s v hv
    simp only [roundAt,(step i).1] at hv
    have good (y : FieldWord) : goodX F (idx) (ver) i c (loc i) y = true :=
      ((step i).2 y).mpr (by rw [before i hi]; rfl)
    obtain ⟨cost,a,b,e,_⟩ := single F (idx) (ver) i c (loc i) s card good hv
    exact ⟨cost,by rw [e]; rfl⟩
  · intro s v hv
    simp only [roundAt,(step pivot).1] at hv
    refine drained F (idx) (ver) pivot c (loc pivot) s ?_ hv
    intro y ne
    apply Bool.eq_false_iff.mpr
    intro hy
    have stay := gate.mp pass pivot
    have swap := ((step pivot).2 y).mp hy
    cases e : prior (Q pivot) with
    | none => exact hit e
    | some a =>
      rw [e,Option.getD_some] at stay swap
      exact ne (swap.symm.trans stay)

end DeviceBinding.SharpVec.Replay.HonestRun
