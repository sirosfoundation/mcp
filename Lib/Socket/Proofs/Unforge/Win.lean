-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Cases

/-!
# P1.20 Step 3 of (U): every good extraction wins one named reduction

`GoodE k log r`: the extraction returned `(o, π₂)` with `ok o`, the core's key `pk k`, no logged
vector satisfying `o`'s statement, and compatible pairs. **`win_cases`**: then one of the
reductions' events holds (deterministic; by (J) and the case analysis of the core's result):

- `.key e`: `x + e = 0`, so `rKey` outputs `x`;
- `.genRel m`: `B(m) = 0`, `rRel`'s relation;
- `.sig ops m A e`: a plugin's stated event (`rBrk p`), or a Pedersen relation (`rRel`), or all
  plugin openings agree with the core's; then `m` is fresh (`rForge`), or `m = enc ∘ M` for a
  logged `M`, and either a disclosed message collides under `enc` (`rColl`) or `M` satisfies `o`'s
  statement (`sat_of_agree`), which `GoodE` excludes.
-/

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L} {Msg : Type}

/-- A good extraction. -/
def GoodE (X : PairSocket F G L P S I) (enc : Msg → F) (disclosed : Out → List (Fin L × Msg))
    (k : I.K) (log : List (Fin L → Msg)) (r : ExtOut Out Proof) : Prop :=
  ∃ o π₂, r = some (o, π₂) ∧ S.ok o = true ∧ X.pkOf (S.stmt 0 o) = I.pk k ∧
    (¬ ∃ M ∈ log, Sat X enc disclosed M o) ∧ CompatPairs S X.slot o π₂

/-- **Every good extraction wins one named reduction.** -/
theorem win_cases [Inhabited Msg] (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (hiss : IssLink X enc issOK)
    (k : I.K) (log : List (Fin L → Msg)) (r : ExtOut Out Proof) (hlog : ∀ M ∈ log, issOK M)
    (h : GoodE X enc disclosed k log r) :
    (SigEq X.sg (I.dom (I.pk k)) (I.sk k) (forgeOut X r).1 (forgeOut X r).2.1
        (forgeOut X r).2.2 ∧ (forgeOut X r).1 ∉ log.map fun M i => enc (M i)) ∨
      keyOut X r = I.sk k ∨ IsGenRel (allGens X.sg X.pg) (relOut X r) ∨
      ((collOut enc disclosed log r).1 ≠ (collOut enc disclosed log r).2 ∧
        enc (collOut enc disclosed log r).1 = enc (collOut enc disclosed log r).2) ∨
      ∃ p, ∃ s b, brkOut X p r = some (s, b) ∧ (X.meaning p).breaks s b := by
  classical
  obtain ⟨o, π₂, rfl, hok, hpk, hns, hpairs⟩ := h
  obtain ⟨hc, hpl⟩ := jointMeaning X hcore hplug hwired k o π₂ hok hpk hpairs
  cases hres : X.coreRes o (π₂ 0) with
  | key e =>
    rw [hres] at hc
    refine Or.inr (Or.inl ?_)
    simp only [keyOut, hres]
    exact neg_eq_of_add_eq_zero_left hc
  | genRel m =>
    rw [hres] at hc
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [relOut, relOf, hres]
    exact isGenRel_bm _ _ _ _ hc
  | sig opsC m A e =>
    rw [hres] at hc
    obtain ⟨hC, hfst, hdm, hsig⟩ := hc
    by_cases hb : ∃ p b, X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) = .inr b
    · obtain ⟨p, b, hb⟩ := hb
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, S.stmt p.succ o, b, by simp [brkOut, hb], ?_⟩)))
      have hj := hpl m A e opsC hres p
      rw [hb] at hj
      exact hj
    by_cases hr : ∃ (p : Fin P) (ops : List (F × F)) (w : (X.meaning p).Wit) (a c : F × F),
        X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) = .inl (ops, w) ∧
        (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧ PedRel X.pg a c
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [relOut, relOf, hres, dite_eq_left hr]
      exact isGenRel_ped _ _ _ _ (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hr))))).2.2
    have hag : ∀ p : Fin P, ∃ ops w, List.Forall₂ (Opens X.pg) ((X.meaning p).commits
        (S.stmt p.succ o)) ops ∧
        ((X.meaning p).iss (S.stmt p.succ o) (ops.map Prod.fst) →
          (X.meaning p).rel (S.stmt p.succ o) ops w) ∧
        ops.map Prod.fst = (X.wire p o).map fun b => (opsC.getD b (0, 0)).1 := by
      intro p
      have hj := hpl m A e opsC hres p
      have hs := hplug p _ _ _ (hpairs p.succ)
      revert hj hs
      cases hext : X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) with
      | inr b => exact absurd ⟨p, b, hext⟩ hb
      | inl ow =>
        obtain ⟨ops, w⟩ := ow
        intro hj hs
        rcases hj with ⟨a, c, hmem, hped⟩ | ⟨hagree, -⟩
        · exact absurd ⟨p, ops, w, a, c, hext, hmem, hped⟩ hr
        · exact ⟨ops, w, hs.1, hs.2, hagree⟩
    by_cases hm : m ∈ log.map fun M i => enc (M i)
    · obtain ⟨M, hMlog, rfl⟩ := List.mem_map.mp hm
      by_cases hcoll : ∃ M ∈ log, ∃ jv ∈ disclosed o, M jv.1 ≠ jv.2 ∧ enc (M jv.1) = enc jv.2
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        simp only [collOut, dite_eq_left hcoll]
        exact (Classical.choose_spec (Classical.choose_spec hcoll).2).2
      · exfalso
        refine hns ⟨M, hMlog, sat_of_agree X enc issOK disclosed hwired hiss hok hC hfst
          (hlog M hMlog) (fun jv hjv => ?_) hag⟩
        by_contra hne
        refine hcoll ⟨M, hMlog, jv, hjv, hne, ?_⟩
        exact hdm (jv.1, enc jv.2) (by rw [hdisc o hok]; exact List.mem_map_of_mem hjv)
    · refine Or.inl ⟨?_, ?_⟩
      · simp only [forgeOut, hres]
        rw [← hpk, ← hdom o hok]
        exact hsig
      · simpa only [forgeOut, hres] using hm

end Socket
