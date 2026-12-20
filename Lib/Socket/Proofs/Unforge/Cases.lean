-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Adv
import Socket.Proofs.Joint

/-!
# P1.19 Step 3 of (U): the explicit relations and `Sat` from agreeing openings

* `isGenRel_bm`, `isGenRel_ped`: `B(m) = 0` and a Pedersen relation are explicit relations among
  the generators (`IsGenRel`), in the form `relOf` outputs.
* `sat_of_agree`: if the core's opened messages are `enc ∘ M`, every plugin's openings agree with
  the core's at the wired positions, open the plugin's commitments, and the plugin's relation
  holds whenever the issuance predicate does, then `M` satisfies the output's statement (`Sat`),
  given the issuer's acceptance of `M` (`IssLink`) and that `M` has the disclosed messages.
-/

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L : ℕ}

theorem sum_zipWith_ofFn : ∀ {n : ℕ} (a : Fin n → F) (g : Fin n → G),
    (List.zipWith (· • ·) (List.ofFn a) (List.ofFn g)).sum = ∑ i, a i • g i
  | 0, _, _ => by simp
  | n + 1, a, g => by
      rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
        sum_zipWith_ofFn (fun i => a i.succ) (fun i => g i.succ), Fin.sum_univ_succ]

/-- `B(m) = 0` is an explicit relation among the generators. -/
theorem isGenRel_bm (sg : SigGens G L) (pg : PedGens G) (dom : F) (m : Fin L → F)
    (h : Bm sg dom m = 0) :
    IsGenRel (allGens sg pg) ([1, dom] ++ List.ofFn m ++ [0, 0]) := by
  refine ⟨by simp [allGens], ⟨1, by simp, one_ne_zero⟩, ?_⟩
  rw [allGens, List.zipWith_append (by simp), List.zipWith_append (by simp)]
  simp only [List.sum_append, sum_zipWith_ofFn]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
    one_smul, zero_smul, add_zero]
  rw [← h, Bm, add_assoc]

/-- A Pedersen relation is an explicit relation among the generators. -/
theorem isGenRel_ped (sg : SigGens G L) (pg : PedGens G) (a c : F × F) (h : PedRel pg a c) :
    IsGenRel (allGens sg pg) ([0, 0] ++ List.replicate L 0 ++ [a.1 - c.1, a.2 - c.2]) := by
  refine ⟨by simp [allGens], ?_, ?_⟩
  · by_contra hz
    push Not at hz
    have h1 : a.1 - c.1 = 0 := hz _ (by simp)
    have h2 : a.2 - c.2 = 0 := hz _ (by simp)
    exact h.1 (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  · rw [allGens, List.zipWith_append (by simp), List.zipWith_append (by simp),
      ← List.ofFn_const, List.sum_append, List.sum_append, sum_zipWith_ofFn]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
      zero_smul, add_zero, Finset.sum_const_zero, zero_add]
    exact h.2

variable {P : ℕ} {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L} {Msg : Type}

/-- The core's opened messages at a wired position. -/
theorem wired_open (X : PairSocket F G L P S I) (hwired : X.Wired) {o : Out} (hok : S.ok o = true)
    {opsC : List (F × F)} {m : Fin L → F}
    (hC : List.Forall₂ (Opens X.pg) (X.coreC (S.stmt 0 o)) opsC)
    (hfst : opsC.map Prod.fst = (X.cidx (S.stmt 0 o)).map m) (p : Fin P) :
    ∀ b ∈ X.wire p o, some (opsC.getD b (0, 0)).1 = ((X.cidx (S.stmt 0 o))[b]?).map m := by
  intro b hb
  have hlt : b < (X.coreC (S.stmt 0 o)).length := (hwired o hok p).1 b hb
  have hl1 : opsC.length = (X.coreC (S.stmt 0 o)).length := hC.length_eq.symm
  have hl2 : opsC.length = (X.cidx (S.stmt 0 o)).length := by
    simpa using congrArg List.length hfst
  have hb1 : b < opsC.length := hl1 ▸ hlt
  have hb2 : b < (X.cidx (S.stmt 0 o)).length := hl2 ▸ hb1
  rw [List.getD_eq_getElem opsC (0, 0) hb1, List.getElem?_eq_getElem hb2, Option.map_some]
  have := congrArg (fun l => l[b]?) hfst
  simp only [List.getElem?_map, List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2,
    Option.map_some, Option.some.injEq] at this
  rw [this]

/-- **`Sat` from agreeing openings.** -/
theorem sat_of_agree (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (disclosed : Out → List (Fin L × Msg)) (hwired : X.Wired) (hiss : IssLink X enc issOK)
    {o : Out} (hok : S.ok o = true) {opsC : List (F × F)} {M : Fin L → Msg}
    (hC : List.Forall₂ (Opens X.pg) (X.coreC (S.stmt 0 o)) opsC)
    (hfst : opsC.map Prod.fst = (X.cidx (S.stmt 0 o)).map fun j => enc (M j)) (hM : issOK M)
    (hdisc : ∀ jv ∈ disclosed o, M jv.1 = jv.2)
    (hplug : ∀ p : Fin P, ∃ ops w, List.Forall₂ (Opens X.pg) ((X.meaning p).commits
      (S.stmt p.succ o)) ops ∧
      ((X.meaning p).iss (S.stmt p.succ o) (ops.map Prod.fst) →
        (X.meaning p).rel (S.stmt p.succ o) ops w) ∧
      ops.map Prod.fst = (X.wire p o).map fun b => (opsC.getD b (0, 0)).1) :
    Sat X enc disclosed M o := by
  refine ⟨hdisc, fun p => ?_⟩
  obtain ⟨ops, w, hops, hrel, hagree⟩ := hplug p
  have hw := wired_open X hwired hok hC hfst p
  have hsome : ops.map (fun a => some a.1) = (X.wire p o).map fun b =>
      ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j) := by
    rw [show (fun a : F × F => some a.1) = some ∘ Prod.fst from rfl, ← List.map_map, hagree,
      List.map_map]
    exact List.map_congr_left hw
  refine ⟨ops, w, hsome, hops, hrel ?_⟩
  have h := hiss M o p hM
  have hfm : (X.wire p o).filterMap (fun b => ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j))
      = ops.map Prod.fst := by
    rw [hagree, ← List.filterMap_eq_map]
    exact (List.filterMap_congr fun b hb => (hw b hb).symm)
  rwa [hfm] at h

end Socket
