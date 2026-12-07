-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Win

/-! # Joint recovery of the original issuer record and the actual component outputs

The record reader picks the first successful issuance whose encoded vector matches the BBS
extractor output. All openings and witnesses below come from evaluating the extractors on the
original and its returned siblings. No failure of the existential satisfaction predicate
is required. -/

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L} {Msg : Type}

open Classical in
/-- Select one record by its full vector, using the core result of this pair. -/
noncomputable def recoveryRecord (X : PairSocket F G L P S I) (enc : Msg → F)
    (log : List (Fin L → Msg)) (o : Out) (π₂ : (i : Fin (P + 1)) → Proof i) :
    Option (Fin L → Msg) :=
  match X.coreRes o (π₂ 0) with
  | .sig _ m _ _ => log.find? fun M => decide ((fun i => enc (M i)) = m)
  | _ => none

/-- Specification of a successful recovery. The result equations fix every witness and
opening to the values actually returned. The ordered wiring identifies even the blindings. -/
def RecoveryChecked (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (disclosed : Out → List (Fin L × Msg)) (k : I.K) (log : List (Fin L → Msg))
    (o : Out) (π₂ : (i : Fin (P + 1)) → Proof i) : Prop :=
  ∃ M opsC A e, recoveryRecord X enc log o π₂ = some M ∧ M ∈ log ∧ issOK M ∧
    X.coreRes o (π₂ 0) = .sig opsC (fun i => enc (M i)) A e ∧
    SigEq X.sg (I.dom (I.pk k)) (I.sk k) (fun i => enc (M i)) A e ∧
    (∀ jv ∈ disclosed o, M jv.1 = jv.2) ∧
    List.Forall₂ (Opens X.pg) (X.coreC (S.stmt 0 o)) opsC ∧
    opsC.map Prod.fst = (X.cidx (S.stmt 0 o)).map (fun i => enc (M i)) ∧
    ∀ p : Fin P, ∃ ops w, X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) =
      .inl (ops, w) ∧ ops = (X.wire p o).map (fun b => opsC.getD b (0, 0)) ∧
      ops.map (fun x => some x.1) = (X.wire p o).map
        (fun b => ((X.cidx (S.stmt 0 o))[b]?).map (fun i => enc (M i))) ∧
      (X.meaning p).rel (S.stmt p.succ o) ops w

/-- Every compatible joint extraction at the original issuer gives a checked recovery
or one of the same named reduction outcomes as presentation unforgeability. -/
theorem recovery_cases [Inhabited Msg] (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (hiss : IssLink X enc issOK)
    (k : I.K) (log : List (Fin L → Msg)) (o : Out) (π₂ : (i : Fin (P + 1)) → Proof i) (hlog : ∀ M ∈ log, issOK M)
    (hok : S.ok o = true) (hpk : X.pkOf (S.stmt 0 o) = I.pk k)
    (hpairs : CompatPairs S X.slot o π₂) :
    let r : ExtOut Out Proof := some (o, π₂)
    RecoveryChecked X enc issOK disclosed k log o π₂ ∨
    (SigEq X.sg (I.dom (I.pk k)) (I.sk k) (forgeOut X r).1 (forgeOut X r).2.1
        (forgeOut X r).2.2 ∧ (forgeOut X r).1 ∉ log.map fun M i => enc (M i)) ∨
      keyOut X r = I.sk k ∨ IsGenRel (allGens X.sg X.pg) (relOut X r) ∨
      ((collOut enc disclosed log r).1 ≠ (collOut enc disclosed log r).2 ∧
        enc (collOut enc disclosed log r).1 = enc (collOut enc disclosed log r).2) ∨
      ∃ p, ∃ s b, brkOut X p r = some (s, b) ∧ (X.meaning p).breaks s b := by
  classical
  dsimp only
  obtain ⟨hc, hpl⟩ := jointMeaning X hcore hplug hwired k o π₂ hok hpk hpairs
  cases hres : X.coreRes o (π₂ 0) with
  | key e =>
    rw [hres] at hc
    right
    refine Or.inr (Or.inl ?_)
    simp only [keyOut, hres]
    exact neg_eq_of_add_eq_zero_left hc
  | genRel m =>
    rw [hres] at hc
    right
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [relOut, relOf, hres]
    exact isGenRel_bm _ _ _ _ hc
  | sig opsC m A e =>
    rw [hres] at hc
    obtain ⟨hC, hfst, hdm, hsig⟩ := hc
    by_cases hb : ∃ p b, X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) = .inr b
    · obtain ⟨p, b, hb⟩ := hb
      right
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, S.stmt p.succ o, b, by simp [brkOut, hb], ?_⟩)))
      have hj := hpl m A e opsC hres p
      rw [hb] at hj
      exact hj
    by_cases hr : ∃ (p : Fin P) (ops : List (F × F)) (w : (X.meaning p).Wit) (a c : F × F),
        X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) = .inl (ops, w) ∧
        (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧ PedRel X.pg a c
    · right
      refine Or.inr (Or.inr (Or.inl ?_))
      simp only [relOut, relOf, hres, dite_eq_left hr]
      exact isGenRel_ped _ _ _ _ (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hr))))).2.2
    let sameVector := fun M : Fin L → Msg => decide ((fun i => enc (M i)) = m)
    cases hfind : log.find? sameVector with
    | none =>
      right
      left
      refine ⟨?_, ?_⟩
      · simp only [forgeOut, hres]
        rw [← hpk, ← hdom o hok]
        exact hsig
      · simp only [forgeOut, hres]
        rintro h
        obtain ⟨M, hM, hm⟩ := List.mem_map.mp h
        have hno := List.find?_eq_none.mp hfind M hM
        simp [sameVector, hm] at hno
    | some M =>
      have hM := List.mem_of_find?_eq_some hfind
      have hm : (fun i => enc (M i)) = m := of_decide_eq_true (show sameVector M = true from List.find?_some hfind)
      by_cases hcoll : ∃ v ∈ log, ∃ jv ∈ disclosed o, v jv.1 ≠ jv.2 ∧ enc (v jv.1) = enc jv.2
      · right
        refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        simp only [collOut, dite_eq_left hcoll]
        exact (Classical.choose_spec (Classical.choose_spec hcoll).2).2
      left
      refine ⟨M, opsC, A, e, ?_, hM, hlog M hM, hm.symm ▸ hres, ?_, ?_, hC, hm.symm ▸ hfst, ?_⟩
      · simpa only [recoveryRecord, hres] using hfind
      · rw [hm, ← hpk, ← hdom o hok]
        exact hsig
      · intro jv hjv
        by_contra hne
        refine hcoll ⟨M, hM, jv, hjv, hne, ?_⟩
        have hd := hdm (jv.1, enc jv.2) (by rw [hdisc o hok]; exact List.mem_map_of_mem hjv)
        simpa only [← hm] using hd
      · intro p
        have hs := hplug p _ _ _ (hpairs p.succ)
        cases hext : X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) with
        | inr b => exact absurd ⟨p, b, hext⟩ hb
        | inl ow =>
          obtain ⟨ops, w⟩ := ow
          rw [hext] at hs
          obtain ⟨hopens, hrel⟩ := hs
          obtain ⟨hws, hcom⟩ := hwired o hok p
          rw [hcom] at hopens
          have hcoreOp := forall₂_wire hC hws
          have heq : ops = (X.wire p o).map (fun b => opsC.getD b (0, 0)) := by
            refine eq_of_zip_eq (hopens.length_eq.symm.trans hcoreOp.length_eq) ?_
            intro a c hmem
            by_contra hne
            obtain ⟨d, ha, hc'⟩ := zip_opens_same hopens hcoreOp a c hmem
            exact hr ⟨p, ops, w, a, c, hext, hmem, pedRel_of_opens ha hc' hne⟩
          have hw := wired_open X hwired hok hC (hm.symm ▸ hfst) p
          refine ⟨ops, w, rfl, heq, ?_, hrel ?_⟩
          · rw [heq, List.map_map]
            exact List.map_congr_left hw
          · have hi := hiss M o p (hlog M hM)
            have hvals : (X.wire p o).filterMap (fun b => ((X.cidx (S.stmt 0 o))[b]?).map
                (fun i => enc (M i))) = ops.map Prod.fst := by
              rw [heq, List.map_map, ← List.filterMap_eq_map]
              exact List.filterMap_congr fun b hb => (hw b hb).symm
            rwa [hvals] at hi

end Socket
