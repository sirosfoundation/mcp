-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplaySetting
import Socket.Credential.Decoration
import Socket.Credential.ReplayTrace

/-! The public checks followed by the original keyed gate give exactly
the wallet decision at all three retained words. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem scalar_eq (u : BLSScalar) (w : FieldWord) :
    u.val = bbsScalarView w ↔ u = scalarAnswer w := by
  rw [← scalarAnswer_val]
  exact ⟨fun h => ZMod.val_injective _ h,congrArg ZMod.val⟩

theorem holder_accepts (f : Front L N D) (a : Credential.BbsSharp.HolderProof BLSScalar) (w : FieldWord) :
    (compactScalarWordFS holderFS).accepts f (a,w) w =
      (holderCompact f.statement).accepts f.statement a (scalarAnswer w) := by
  rw [compactScalarWordFS_accepts]
  simp only [CompactFS.accepts,holderFS,holderCompact,scalar_eq]
  rfl

theorem validity_accepts (f : Front L N D) (a : Proof BLSScalar L N) (w : FieldWord) :
    (compactScalarWordFS validityFS).accepts f (a,w) w =
      (compact f.statement).accepts f.statement a (scalarAnswer w) := by
  rw [compactScalarWordFS_accepts]
  simp only [CompactFS.accepts,validityFS,compact,scalar_eq]
  rfl

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
local notation "V" => setting p n hash

theorem challenged (z : Decor L N D) (i : Fin 3) :
    ((V).fs i).chal ((V).stmt i z) ((V).proof i z) = z.2 i := by
  fin_cases i <;> rfl

theorem reads (z : Decor L N D) (a : Words) (h : (V).accepts z a = true) :
    z.2 = a := by
  funext i
  have E := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i)
  exact (challenged p n hash z i).symm.trans (of_decide_eq_true (Bool.and_eq_true_iff.mp E).2)

theorem decision (x : BLSScalar) (z : Decor L N D) :
    Accepted p n hash x z ↔
      (V).accepts z z.2 = true ∧ keyedCheck p x z.1.points = true := by
  let f := front p n hash z.1.points z.1.disclosed
  let check (i : Fin 3) := ((V).fs i).accepts ((V).stmt i z) ((V).proof i z) (z.2 i)
  have h : check 0 =
      (holderCompact f.statement).accepts f.statement z.1.holder (scalarAnswer (z.2 0)) :=
    holder_accepts f z.1.holder (z.2 0)
  have v : check 1 =
      (compact f.statement).accepts f.statement z.1.validity (scalarAnswer (z.2 1)) :=
    validity_accepts f z.1.validity (z.2 1)
  have t : check 2 = (p.date.fs p.bases.pg).accepts f.dateView z.1.date (bbsScalarView (z.2 2)) :=
    compactScalarWordFS_accepts (p.date.fs p.bases.pg) f.dateView z.1.date (z.2 2)
  change ((((keyedCheck p x z.1.points && (V).ok z) &&
    (holderCompact f.statement).accepts f.statement z.1.holder (scalarAnswer (z.2 0))) &&
    (compact f.statement).accepts f.statement z.1.validity (scalarAnswer (z.2 1))) &&
    (p.date.fs p.bases.pg).accepts f.dateView z.1.date (bbsScalarView (z.2 2))) = true ↔ _
  rw [← h, ← v, ← t]
  simp only [StarSetting.accepts, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨K,O⟩,A⟩,B⟩,C⟩
    refine ⟨⟨O,?_⟩,K⟩
    intro i _
    fin_cases i
    · exact A
    · exact B
    · exact C
  · rintro ⟨⟨O,A⟩,K⟩
    exact ⟨⟨⟨⟨K,O⟩,A 0 (List.mem_finRange _)⟩,A 1 (List.mem_finRange _)⟩,A 2 (List.mem_finRange _)⟩


open OracleComp OracleSpec ENNReal
open Socket.Credential


abbrev Table (L N D : ℕ) := Cache (Address L N D) FieldWord
abbrev Prover (L N D : ℕ) := OracleComp (ProverSpec (Address L N D) FieldWord) (Packet L N D)
abbrev Saved (L N D : ℕ) := Decor L N D × Option (Siblings L N)
abbrev Raw (L N D : ℕ) := (Decor L N D × Words) × Option (Decor L N D × (∀ i, Proofs L N i))

variable [DecidableEq (Address L N D)] (σ : Table L N D) (P : Prover L N D) (q : ℕ)

def augmented : OracleComp (ProverSpec (Address L N D) FieldWord) (Decor L N D) :=
  Decoration.append (key p n hash) P

omit [DecidableEq (Address L N D)] in
theorem calls (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (augmented p n hash P) (· matches .inr _) (q + 3) := by
  refine isQueryBoundP_bind ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp bound) (fun o _ => ?_)
  exact isQueryBoundP_bind (m := 0) (WordReader.calls (R := FieldWord) (key p n hash o))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

noncomputable def original : ProbComp (Decor L N D) :=
  Decoration.original (key p n hash) σ P

noncomputable def full : ProbComp (Raw L N D × ℕ) :=
  Trace.replay (V) slots (q+3) (simulateQ (cacheFirst σ) (augmented p n hash P))

def keep (r : Raw L N D) : Saved L N D :=
  (r.1.1,r.2.map fun t => siblings t.2)

noncomputable def trial : ProbComp (Saved L N D × ℕ) :=
  (fun r => (keep r.1,r.2)) <$> full p n hash σ P q

local notation "A" => augmented p n hash P
local notation "R" => full p n hash σ P q
local notation "T" => trial p n hash σ P q

theorem full_law (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    (fun r => Trace.fromLive σ (V) r.1.1) <$> R =ᵈ
      (fun z => (z,z.2)) <$> original p n hash σ P := by
  have law := Trace.original_law (V) slots σ A (q+3)
    (isQueryBoundP_cacheFirst σ A (q+3)
      ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p n hash P q bound)))
  rw [augmented, Decoration.append_law (V) _ (hash_key p n hash)] at law
  exact law

/-- All outcomes, including failed keyed checks or replay, retain the
packet and the live verifier's actual replies, even on a prior hit. -/
theorem original_law (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    (fun r => r.1.1) <$> T =ᵈ original p n hash σ P := by
  have law := (full_law p n hash σ P q bound).map Prod.fst
  have e : (fun a : Decor L N D => a) <$> original p n hash σ P = original p n hash σ P :=
    id_map _
  simp only [trial,Functor.map_map,keep,Trace.fromLive,e] at law ⊢
  exact law

theorem cost : expRuns T ≤ (q : ℝ≥0∞) + 7 := by
  have X := FirstAccepting.extract_cost (V) slots 1 (mult p n hash)
    (q+3) (simulateQ (cacheFirst σ) A)
  rw [← Trace.forget_law, expRuns_eq_expectedCalls] at X
  have h := Rewinding.expectedCalls_map_output Prod.snd R
  rw [expRuns_eq_expectedCalls,trial,Rewinding.expectedCalls_map_output]
  unfold full at h
  rw [h] at X
  exact X.trans (le_of_eq (by push_cast; ring))

theorem supported {r} (mem : r ∈ support T) {s} (got : r.1.2 = some s) :
    Native p n hash r.1.1.1 s := by
  rw [trial,support_map] at mem
  obtain ⟨u,hu,rfl⟩ := mem
  change u.1.2.map (fun t => siblings t.2) = some s at got
  cases h : u.1.2 with
  | none => simp [h] at got
  | some z =>
    obtain ⟨o,b⟩ := z
    rw [h, Option.map_some, Option.some.injEq] at got
    subst s
    have same := (Trace.same_original (V) slots (q+3) _ hu h).1
    change Native p n hash u.1.1.1.1 _
    rw [same]
    refine native p n hash o b ?_
    have ht : (some (o,b),u.2) ∈ support
        (FirstAccepting.extract (V) slots (q+3) (simulateQ (cacheFirst σ) A)) := by
      rw [← Trace.forget_law,support_map]
      exact ⟨u,hu,congrArg (fun x => (x,u.2)) h⟩
    rw [support_eq_of_evalDistEq (FirstAccepting.extract_evalDistEq (V) slots (q+3)
      (simulateQ (cacheFirst σ) A)), mem_support_bind_iff] at ht
    obtain ⟨F,hF,h⟩ := ht
    rw [support_map] at h
    obtain ⟨⟨t,k⟩,ht,h⟩ := h
    cases t with
    | none =>
      have hn : (none : Option (Decor L N D × (∀ i, Proofs L N i))) = some (o,b) := congrArg Prod.fst h
      cases hn
    | some t =>
      have good := FirstAccepting.retained_compatPairs (V) slots (q+3)
        (simulateQ (cacheFirst σ) A) F hF ht
      have both : some (t.2.1.out,fun i => (V).proof i (t.2.2 i).2.out) = some (o,b) :=
        congrArg Prod.fst h
      have eq := Option.some.inj both
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact good.2.2

end DeviceBinding.SharpVec.Replay
