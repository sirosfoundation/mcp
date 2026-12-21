-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Controller
import DeviceBinding.SharpMixClaims

/-! The holder schedule reuses the service comparison, signed-row
interpretation, four-slot replay and classification. Only the original
observer state is exported to the final phase. The release cap counts
actual credential slots and covers deferred calls even on refusal. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
variable [DecidableEq (Address L N D)] {n users : ℕ} {S T : Type}
    [SampleableType T] (a : Schedule L N D k n users Raw S)
    (encode : T → PluginNonce)
    (P : Config L N D → S → T →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

noncomputable def execute :=
  Tree.play (sign p x pol) (actual p hash pm cyclic x pol) Tree.snapshot
    (plan p pm pol a) (fun _ => none) []
noncomputable def before :=
  Tree.charge (sign p x pol) (actual p hash pm cyclic x pol)
    (fun _ q => (occupied q.2 : ℝ≥0∞) / blsOrder) (plan p pm pol a) (fun _ => none)

def space := a.cap.reads + 4 * a.cap.shows
noncomputable def maximum :=
  ((a.cap.shows * a.cap.reads + 4 * a.cap.shows.choose 2 : ℕ) : ℝ≥0∞) / blsOrder
theorem resources (setup : Setup p x) :
    before p hash pm cyclic x pol a ≤ maximum a ∧
    ∀ z ∈ support (execute p hash pm cyclic x pol a), CacheSize z.1.2.1 (space a) ∧
      MultiUser.Proven (sign p x pol) z.2 := by
  have H := (world p hash pm cyclic x pol setup).resources (game p pm pol a) 0
    ⟨[],le_rfl,fun _ h => by contradiction⟩
  unfold Port.World.peak at H
  simp only [Nat.zero_add] at H
  exact ⟨H.1,fun z hz => ⟨(H.2 z hz).1,(H.2 z hz).2.1⟩⟩

local notation "Ch" => channel p pm pol
local notation "ReadyRun" => execute p hash pm cyclic x pol a
local notation "J" => (game p pm pol a)
local notation "Stop" => (fun z : (Ch).End (Memory n users S) =>
  afterClient p hash pm encode P q (Memory.publicState (Prod.fst z)) (Prod.fst (Prod.snd z)))
local notation "Pub" => publicShow p hash pm cyclic pol
local notation "Plan" => plan p pm pol a

noncomputable def startGame : ProbComp
    (S × Exposure.Tbl L N D × Audit L N D k n Raw × Log L Raw) :=
  (fun z => (z.1.1.publicState,z.1.2.1,(z.1.2.2,z.2),rows p pol z.2)) <$> ReadyRun
local notation "I" => startGame p hash pm cyclic x pol a
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
noncomputable def retained := Blocks.trial Keys I (P p) Settings slots q
noncomputable def original := Blocks.original Keys I (P p)
theorem valid (setup : Setup p x) {v} (h : v ∈ support I) :
    CacheSize v.2.1 (space a) ∧ v.2.2.2 = rows p pol v.2.2.1.2 ∧
    MultiUser.Proven (sign p x pol) v.2.2.1.2 ∧
    ∀ r ∈ v.2.2.2, Logged p x pol r.raw r.input.1 r := by
  rw [startGame,support_map] at h
  obtain ⟨z,hz,rfl⟩ := h
  have H := (resources p hash pm cyclic x pol a setup).2 z hz
  exact ⟨H.1,rfl,H.2,recorded p x pol H.2⟩

noncomputable def reporter : OracleComp (SignerSpec L Raw) (T × Saved L N D k) :=
  client grant Pub Stop Plan

theorem call_bound :
    IsQueryBoundP (reporter p hash pm cyclic pol a encode P q) (fun u => u.isRight = true)
      (a.cap.issues + a.cap.corruptions) :=
  calls _ _ _ _ _ _ (Port.checked (J).steps
    (Port.start (Ch) n (J).first (fun _ => none) a.cap)).2

noncomputable def fee :=
  (a.cap.corruptions : ℝ≥0∞) * (1 / blsOrder) + before p hash pm cyclic x pol a
local notation "Mapped" => (fun z : (T × Saved L N D k) × Ledger L Raw =>
  (Prod.fst z,inputs (successful p x pol (Prod.snd z))))
local notation "Client" => reporter p hash pm cyclic pol a encode P q
noncomputable def sent :=
  (fun z => (z.1,inputs z.2)) <$> (Honest.Online.challenge p x pol (fun _ => Client))
noncomputable def scored := (ReadyRun) >>= fun z =>
  (fun b => (b,targets pol (MultiUser.entitled z.2))) <$> Stop z.1

noncomputable local instance : Inhabited Signature := ⟨(0,0)⟩
theorem comparison (setup : Setup p x) :
    Session.tv (sent p hash pm cyclic x pol a encode P q)
      (scored p hash pm cyclic x pol a encode P q) ≤ fee p hash pm cyclic x pol a := by
  have E := projection p x pol grant Pub Stop Plan [] [] rfl
  have H := (world p hash pm cyclic x pol setup).publicComparison J 0
    ⟨[],le_rfl,fun _ h => by contradiction⟩ (fun z => pending (coin p x pol z)) grant
    (1 / blsOrder) (splitLaw p pm x pol setup) (refusal p pm pol)
    (fun z l => (fun w => (w,targets pol l)) <$> Stop z)
  unfold sent Honest.Online.challenge
  rw [Functor.map_map]
  change Session.tv ((Mapped) <$> (simulateQ (signer p x pol) Client).run []) _ ≤ _
  unfold reporter
  rw [E]
  exact H

local notation "RunT" => retained p hash pm cyclic x pol a encode P q
local notation "Orig" => original p hash pm cyclic x pol a encode P

theorem project :
    (fun r => (r.1.2,inputs r.1.1.2)) <$> RunT = scored p hash pm cyclic x pol a encode P q := by
  simp only [retained,Blocks.trial,map_bind,startGame,scored,afterClient,
    bind_map_left,Functor.map_map,rowLaw]

noncomputable def risk :=
  Pr{let z ← Honest.Online.challenge p x pol (fun _ => Client)}[ProviderWin p hash pm x encode z]

theorem transfer (setup : Setup p x) :
    Pr{let r ← RunT}[ProviderWin p hash pm x encode (r.1.2,r.1.1.2)] ≤
      risk p hash pm cyclic x pol a encode P q + fee p hash pm cyclic x pol a := by
  let : MeasurableSpace ((T × Saved L N D k) × List (Honest.Input L)) := ⊤
  have H := comparison p hash pm cyclic x pol a encode P q setup
  have d := (prEvent_le_prEvent_add_measureETVDist
    (scored p hash pm cyclic x pol a encode P q) (sent p hash pm cyclic x pol a encode P q)
    (win p hash pm x encode pol) Measurable.of_discrete).trans
      (add_le_add le_rfl ((measureETVDist_comm _ _).trans_le H))
  rw [← project p hash pm cyclic x pol a encode P q,sent,prEvent_map,prEvent_map] at d
  simp only [win_iff] at d
  refine le_trans ?_ d
  exact prEvent_mono _ _ _ fun r h => ⟨r.1.1.2,rfl,h⟩

theorem history (setup : Setup p x) {r} (mem : r ∈ support RunT) :
    r.1.1.2 = rows p pol r.1.1.1.2 ∧ MultiUser.Proven (sign p x pol) r.1.1.1.2 ∧
    ∀ z ∈ r.1.1.2, Logged p x pol z.raw z.input.1 z := by
  simp only [retained,Blocks.trial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,b,log⟩,h,n,_,z,_,rfl⟩ := mem
  exact (valid p hash pm cyclic x pol a setup h).2

theorem replay (setup : Setup p x) [Fintype T]
    (inj : Function.Injective encode)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    Pr{let r ← RunT}[Accepted p (encode r.1.2.1) hash pm x r.1.2.2.1 ∧
      ¬ Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2] ≤
      ((space a) : ℝ≥0∞) / Fintype.card T +
        ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 := by
  refine ⟨Blocks.prefix_law Keys I (P p) Settings slots q
    (fun t => hash_key p (encode t) hash pm)
      (fun st t => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (bound st t)),?_,?_⟩
  · have h := Blocks.prefix_missing Keys I (P p) Settings slots q
      (fun t => hash_key p (encode t) hash pm)
      (fun st t => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (bound st t)) (fun t => mult p (encode t) hash pm)
      charges (fun _ t => Accepted p (encode t) hash pm x)
      (fun _ t o h => ((decision p (encode t) hash pm x o).mp h).1)
      (fun i j y b r u eq => inj (one_nonce p hash pm _ _ y b r u eq)) (space a)
      (fun _ hz => (valid p hash pm cyclic x pol a setup hz).1)
    refine h.trans (le_of_eq ?_)
    unfold Blocks.fee
    have e : (↑(1 : ℕ) * (↑(q+4) + ↑(4 : ℕ)) : ℝ≥0∞) = q + 8 := by push_cast; ring
    rw [e]
  · exact (Blocks.prefix_cost Keys I (P p) Settings slots q
      (fun t => mult p (encode t) hash pm)).trans (le_of_eq (by push_cast; ring))

theorem separate (setup : Setup p x) {z} (hz : z ∈ support Orig) :
    z.1.2 = rows p pol z.1.1.2 ∧ MultiUser.Proven (sign p x pol) z.1.1.2 ∧
    ∀ r ∈ z.1.2, Logged p x pol r.raw r.input.1 r := by
  simp only [original,Blocks.original,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨st,σ,b,log⟩,h,j,_,v,_,rfl⟩ := hz
  exact (valid p hash pm cyclic x pol a setup h).2

local notation "Pay" => fee p hash pm cyclic x pol a
local notation "Risk" => risk p hash pm cyclic x pol a encode P q
local notation "Fails" => Miss p hash pm x encode
local notation "UnsupportedAt" => Unsupported p hash pm x encode

open Exposure (erase)
variable [Fintype T]
noncomputable def bound :=
  ((space a) : ℝ≥0∞) / Fintype.card T +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (Risk + Pay)

theorem attribution (setup : Setup p x) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode)
    (limited : ∀ st j, IsQueryBoundP (P p st j) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    Pr{let r ← RunT}[Fails (erase r)] ≤ bound p hash pm cyclic x pol a encode P q ∧
    Pr{let z ← Orig}[UnsupportedAt (z.1.2,z.2)] ≤
      Pr{let r ← RunT}[Fails (erase r)] ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 := by
  obtain ⟨law,missing,cost⟩ := replay p hash pm cyclic x pol a encode P q setup inj limited
  refine ⟨law,?_,?_,cost⟩
  · have d := transfer p hash pm cyclic x pol a encode P q setup
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add missing d))
    intro r hr bad
    by_cases found : Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2
    · refine .inr ((classify p _ hash pm x _ _ bad.1 found ?_).resolve_left bad.2)
      intro z mem
      have hist := history p hash pm cyclic x pol a encode P q setup hr
      obtain ⟨adm,encoded⟩ := row p x pol _ _ z (hist.2.2 z mem)
      rw [encoded]
      exact seed _ _ adm
    · exact .inl ⟨bad.1,found⟩
  · rw [← law.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ fun r => unsupported_miss p hash pm x encode (erase r)

local notation "Cost" => bound p hash pm cyclic x pol a encode P q
theorem afterInterleaved (setup : Setup p x) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode)
    (limited : ∀ st j, IsQueryBoundP (P p st j) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    (∀ z ∈ support Orig, z.1.2 = rows p pol z.1.1.2 ∧ MultiUser.Proven (sign p x pol) z.1.1.2 ∧
      ∀ r ∈ z.1.2, Logged p x pol r.raw r.input.1 r) ∧
    Pr{let z ← RunT}[Fails (erase z)] ≤ Cost ∧
    Pr{let z ← Orig}[UnsupportedAt (z.1.2,z.2)] ≤ Cost ∧
    Pr{let z ← Orig}[freshFinal encode z.1.1 z.2.1 z.2.2 ∧ UnsupportedAt (z.1.2,z.2)] ≤ Cost ∧
    IsQueryBoundP Client (fun u => u.isRight = true) (a.cap.issues + a.cap.corruptions) ∧
    before p hash pm cyclic x pol a ≤ maximum a ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 ∧
    (∀ st t j, expRuns (Blocks.attempts (Settings j) slots (Keys j) t (P p st j) q) ≤
      (q : ℝ≥0∞) + 9) := by
  obtain ⟨law,miss,none,cost⟩ :=
    attribution p hash pm cyclic x pol a encode P q setup seed inj limited
  have U := none.trans miss
  refine ⟨law,fun _ hz => separate p hash pm cyclic x pol a encode P setup hz,
    miss,U,?_,call_bound p hash pm cyclic pol a encode P q,
    (resources p hash pm cyclic x pol a setup).1,cost,terminal p hash pm encode P q⟩
  exact (prEvent_mono _ _ _ (fun _ h => h.2)).trans U

theorem ceiling (setup : Setup p x) :
    Cost ≤ ((space a) : ℝ≥0∞) / Fintype.card T +
      ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        (Risk + ((a.cap.corruptions : ℝ≥0∞) / blsOrder + maximum a)) := by
  unfold bound fee
  rw [← mul_div_assoc,mul_one]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (resources p hash pm cyclic x pol a setup).1))

end DeviceBinding.SharpVec.WithPm.Mixed.Group
