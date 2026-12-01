-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.Adv
import Socket.Proofs.Unforge.Win
import Socket.Proofs.Tree.Joint

/-!
# P5.4 (U_T₁) Step 3: every good extraction wins one named reduction

As `Socket/Proofs/Unforge/{Cases, Win}.lean`, with (J_T) (`jointTree`) in place of (J) and each
plugin's result from its slot's soundness (`LayoutProof.sound_holds`):
* `sat_of_agreeT`: agreeing openings give `SatT`;
* `win_casesT`: a good extraction (`GoodET`: `ok`, the core's key, no logged vector satisfying
  the statement, right witnesses) wins one named reduction.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L} {Msg : Type}

/-- The core's opened messages at a wired position. -/
theorem wired_openT (X : LayoutSocket F G L P S I) (hwired : X.Wired) {o : Out}
    (hok : S.ok o = true) {opsC : List (F × F)} {m : Fin L → F}
    (hC : List.Forall₂ (Opens X.pg) (X.coreC (S.stmt X.core o)) opsC)
    (hfst : opsC.map Prod.fst = (X.cidx (S.stmt X.core o)).map m) (p : Fin P) :
    ∀ b ∈ X.wire p o, some (opsC.getD b (0, 0)).1 = ((X.cidx (S.stmt X.core o))[b]?).map m := by
  intro b hb
  have hlt : b < (X.coreC (S.stmt X.core o)).length := (hwired o hok p).1 b hb
  have hl1 : opsC.length = (X.coreC (S.stmt X.core o)).length := hC.length_eq.symm
  have hl2 : opsC.length = (X.cidx (S.stmt X.core o)).length := by
    simpa using congrArg List.length hfst
  have hb1 : b < opsC.length := hl1 ▸ hlt
  have hb2 : b < (X.cidx (S.stmt X.core o)).length := hl2 ▸ hb1
  rw [List.getD_eq_getElem opsC (0, 0) hb1, List.getElem?_eq_getElem hb2, Option.map_some]
  have := congrArg (fun l => l[b]?) hfst
  simp only [List.getElem?_map, List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2,
    Option.map_some, Option.some.injEq] at this
  rw [this]

/-- **`SatT` from agreeing openings.** -/
theorem sat_of_agreeT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg)) (hwired : X.Wired)
    (hiss : IssLinkT X enc issOK) {o : Out} (hok : S.ok o = true) {opsC : List (F × F)}
    {Mv : Fin L → Msg} (hC : List.Forall₂ (Opens X.pg) (X.coreC (S.stmt X.core o)) opsC)
    (hfst : opsC.map Prod.fst = (X.cidx (S.stmt X.core o)).map fun j => enc (Mv j))
    (hM : issOK Mv) (hdisc : ∀ jv ∈ disclosed o, Mv jv.1 = jv.2)
    (hplug : ∀ p : Fin P, ∃ ops w, List.Forall₂ (Opens X.pg) ((X.meaning p).commits
      ((X.plug p).stmtAt S o)) ops ∧
      ((X.meaning p).iss ((X.plug p).stmtAt S o) (ops.map Prod.fst) →
        (X.meaning p).rel ((X.plug p).stmtAt S o) ops w) ∧
      ops.map Prod.fst = (X.wire p o).map fun b => (opsC.getD b (0, 0)).1) :
    SatT X enc disclosed Mv o := by
  refine ⟨hdisc, fun p => ?_⟩
  obtain ⟨ops, w, hops, hrel, hagree⟩ := hplug p
  have hw := wired_openT X hwired hok hC hfst p
  have hsome : ops.map (fun a => some a.1) = (X.wire p o).map fun b =>
      ((X.cidx (S.stmt X.core o))[b]?).map fun j => enc (Mv j) := by
    rw [show (fun a : F × F => some a.1) = some ∘ Prod.fst from rfl, ← List.map_map, hagree,
      List.map_map]
    exact List.map_congr_left hw
  refine ⟨ops, w, hsome, hops, hrel ?_⟩
  have h := hiss Mv o p hM
  have hfm : (X.wire p o).filterMap
      (fun b => ((X.cidx (S.stmt X.core o))[b]?).map fun j => enc (Mv j)) = ops.map Prod.fst := by
    rw [hagree, ← List.filterMap_eq_map]
    exact (List.filterMap_congr fun b hb => (hw b hb).symm)
  rwa [hfm] at h

/-- A good extraction. -/
def GoodET (X : LayoutSocket F G L P S I) (enc : Msg → F) (disclosed : Out → List (Fin L × Msg))
    (k : I.K) (log : List (Fin L → Msg)) (r : ExtOutT X) : Prop :=
  ∃ o ws, r = some (o, ws) ∧ S.ok o = true ∧ X.pkOf (S.stmt X.core o) = I.pk k ∧
    (¬ ∃ Mv ∈ log, SatT X enc disclosed Mv o) ∧ ∀ t, (X.layout.proof t).Good S o (ws t)

/-- **Every good extraction wins one named reduction.** -/
theorem win_casesT [Inhabited Msg] (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOKT X enc disclosed) (hdom : DomOKT X) (hiss : IssLinkT X enc issOK)
    (k : I.K) (log : List (Fin L → Msg)) (r : ExtOutT X) (hlog : ∀ Mv ∈ log, issOK Mv)
    (h : GoodET X enc disclosed k log r) :
    (SigEq X.sg (I.dom (I.pk k)) (I.sk k) (forgeOutT X r).1 (forgeOutT X r).2.1
        (forgeOutT X r).2.2 ∧ (forgeOutT X r).1 ∉ log.map fun Mv i => enc (Mv i)) ∨
      keyOutT X r = I.sk k ∨ IsGenRel (allGens X.sg X.pg) (relOutT X r) ∨
      ((collOutT X enc disclosed log r).1 ≠ (collOutT X enc disclosed log r).2 ∧
        enc (collOutT X enc disclosed log r).1 = enc (collOutT X enc disclosed log r).2) ∨
      ∃ p, ∃ s b, brkOutT X p r = some (s, b) ∧ (X.meaning p).breaks s b := by
  classical
  obtain ⟨o, ws, rfl, hok, hpk, hns, hgood⟩ := h
  obtain ⟨hc, hpl⟩ := jointTree X hcore hplug hwired k o (ws 0) (fun p => ws p.succ) hok hpk
    (hgood 0) (fun p => hgood p.succ)
  cases hres : X.coreRes o (ws 0) with
  | key e =>
    rw [hres] at hc
    refine Or.inr (Or.inl ?_)
    simp only [keyOutT, hres]
    exact neg_eq_of_add_eq_zero_left hc
  | genRel m =>
    rw [hres] at hc
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [relOutT, relOfT, hres]
    exact isGenRel_bm _ _ _ _ hc
  | sig opsC m A e =>
    rw [hres] at hc
    obtain ⟨hC, hfst, hdm, hsig⟩ := hc
    by_cases hb : ∃ p b, X.plugRes p o (ws p.succ) = .inr b
    · obtain ⟨p, b, hb⟩ := hb
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, (X.plug p).stmtAt S o, b,
        by simp [brkOutT, hb], ?_⟩)))
      have hj := hpl m A e opsC hres p
      rw [hb] at hj
      exact hj
    by_cases hr : ∃ (p : Fin P) (ops : List (F × F)) (w : (X.meaning p).Wit) (a c : F × F),
        X.plugRes p o (ws p.succ) = .inl (ops, w) ∧
        (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧ PedRel X.pg a c
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [relOutT, relOfT, hres, dite_eq_left hr]
      exact isGenRel_ped _ _ _ _ (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hr))))).2.2
    have hag : ∀ p : Fin P, ∃ ops w, List.Forall₂ (Opens X.pg) ((X.meaning p).commits
        ((X.plug p).stmtAt S o)) ops ∧
        ((X.meaning p).iss ((X.plug p).stmtAt S o) (ops.map Prod.fst) →
          (X.meaning p).rel ((X.plug p).stmtAt S o) ops w) ∧
        ops.map Prod.fst = (X.wire p o).map fun b => (opsC.getD b (0, 0)).1 := by
      intro p
      have hj := hpl m A e opsC hres p
      have hs := LayoutProof.sound_holds S X.pg (X.plug p) (X.meaning p) (X.ext p) o
        (ws p.succ) (hplug p) (hgood p.succ)
      change (X.meaning p).Holds X.pg ((X.plug p).stmtAt S o) (X.plugRes p o (ws p.succ)) at hs
      revert hj hs
      cases hext : X.plugRes p o (ws p.succ) with
      | inr b => exact absurd ⟨p, b, hext⟩ hb
      | inl ow =>
        obtain ⟨ops, w⟩ := ow
        intro hj hs
        rcases hj with ⟨a, c, hmem, hped⟩ | ⟨hagree, -⟩
        · exact absurd ⟨p, ops, w, a, c, hext, hmem, hped⟩ hr
        · exact ⟨ops, w, hs.1, hs.2, hagree⟩
    by_cases hm : m ∈ log.map fun Mv i => enc (Mv i)
    · obtain ⟨Mv, hMlog, rfl⟩ := List.mem_map.mp hm
      by_cases hcoll : ∃ Mv ∈ log, ∃ jv ∈ disclosed o, Mv jv.1 ≠ jv.2 ∧ enc (Mv jv.1) = enc jv.2
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        simp only [collOutT, dite_eq_left hcoll]
        exact (Classical.choose_spec (Classical.choose_spec hcoll).2).2
      · exfalso
        refine hns ⟨Mv, hMlog, sat_of_agreeT X enc issOK disclosed hwired hiss hok hC hfst
          (hlog Mv hMlog) (fun jv hjv => ?_) hag⟩
        by_contra hne
        refine hcoll ⟨Mv, hMlog, jv, hjv, hne, ?_⟩
        exact hdm (jv.1, enc jv.2) (by rw [hdisc o hok]; exact List.mem_map_of_mem hjv)
    · refine Or.inl ⟨?_, ?_⟩
      · simp only [forgeOutT, hres]
        rw [← hpk, ← hdom o hok]
        exact hsig
      · simpa only [forgeOutT, hres] using hm

end Socket
