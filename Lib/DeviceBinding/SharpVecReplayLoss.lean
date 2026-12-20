-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayTrial
import Socket.Credential.TraceLimit

/-! First-accepting loss at actual verifier addresses. A prior table is
arbitrary. Only a hit at one of the returned packet's three verifier
queries needs to be charged. The private key is used only in the event.
The quantity q excludes the three calls collecting the verifier words. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
variable [DecidableEq (Address L N D)] (σ : Table L N D) (P : Prover L N D) (q : ℕ)
local notation "V" => setting p n hash
local notation "A" => augmented p n hash P
local notation "R" => full p n hash σ P q
local notation "T" => trial p n hash σ P q

noncomputable def loss (q : ℕ) : ℝ≥0∞ :=
  ((q + 6) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

def Fresh (o : Packet L N D) : Prop :=
  ∀ i, σ (key p n hash o i) = none

omit [DecidableEq (Address L N D)] in
private theorem subtract {α : Type} (run : ProbComp α) (a b : α → Prop)
    (ε : ℝ≥0∞)
    (h : Pr{let z ← run}[a z] ≤ Pr{let z ← run}[a z ∧ b z] + ε) :
    Pr{let z ← run}[a z ∧ ¬ b z] ≤ ε := by
  have finite : Pr{let z ← run}[a z ∧ b z] ≠ ⊤ := prEvent_ne_top _
  refine (ENNReal.add_le_add_iff_left finite).mp ?_
  rw [← prEvent_eq_prEvent_and_add_prEvent_and_not run a b]
  exact h

theorem fresh_missing (x : BLSScalar)
    (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    Pr{let r ← T}[(Accepted p n hash x r.1.1 ∧ Fresh p n hash σ r.1.1.1) ∧
        ¬ Found p n hash r.1.1 r.1.2] ≤ loss q := by
  let W (o : Decor L N D) := Accepted p n hash x o ∧ Fresh p n hash σ o.1
  let E (o : Decor L N D) (w : Words) := (V).accepts o w = true ∧ W o
  have start := game2_le_starVerifyRun (restrictS (V) W) σ A E
    (fun o w h => accepts_restrict W o w h)
  have same : game2 (restrictS (V) W) σ A = game2 (V) σ A := rfl
  rw [same, augmented, Decoration.append_law (V) _ (hash_key p n hash), prEvent_map] at start
  have hq := isQueryBoundP_cacheFirst σ A (q+3)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p n hash P q bound))
  have win := tsub_le_iff_right.mp
    (FirstAccepting.firstAcceptingPair (V) slots 1 BbsDate.ell (mult p n hash)
      slot_bound (q+3) (simulateQ (cacheFirst σ) A) hq W).1
  rw [← Trace.forget_law,prEvent_map] at win
  refine subtract T (fun r => W r.1.1) (fun r => Found p n hash r.1.1 r.1.2) (loss q) ?_
  have law := (original_law p n hash σ P q bound).prEvent_eq W
  rw [prEvent_map] at law
  rw [law]
  refine le_trans (b := Pr{let z ← Decoration.original (key p n hash) σ P}[
    E z z.2 ∧ ∀ i, σ ((V).hashOf i z) = none]) ?_ (start.trans (win.trans ?_))
  · apply prEvent_mono
    intro z h
    refine ⟨⟨((decision p n hash x z).mp h.1).1,h⟩,?_⟩
    intro i
    exact (hash_key p n hash z.1 z.2 i).symm ▸ h.2 i
  · rw [trial,prEvent_map]
    refine add_le_add ?_ (le_of_eq ?_)
    · refine prEvent_mono_of_support _ _ _ ?_
      rintro r hr ⟨o,b,h,_,w,pairs⟩
      have eq := (Trace.same_original (V) slots (q+3) (simulateQ (cacheFirst σ) A) hr h).1
      change W r.1.1.1 ∧ Found p n hash r.1.1.1 (r.1.2.map fun t => siblings t.2)
      change r.1.2 = some (o,b) at h
      rw [eq,h]
      exact ⟨w, siblings b, rfl, native p n hash o b pairs⟩
    · unfold loss
      have equal : ((↑(1 : ℕ) * (↑(q+3) + ↑(3 : ℕ))) : ℝ≥0∞) = q + 6 := by
        push_cast
        ring
      exact congrArg (fun y : ℝ≥0∞ => y * BbsDate.ell / Fintype.card FieldWord) equal

theorem empty_missing (x : BLSScalar)
    (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    Pr{let r ← trial p n hash (fun _ => none) P q}[Accepted p n hash x r.1.1 ∧
        ¬ Found p n hash r.1.1 r.1.2] ≤ loss q :=
  (prEvent_mono _ _ _ fun _ h => ⟨⟨h.1,fun _ => rfl⟩,h.2⟩).trans
    (fresh_missing p n hash (fun _ => none) P q x bound)

end DeviceBinding.SharpVec.Replay

/-! Every actual public address determines at most one nonce, across
all three roles. In particular there is no factor three in the prior
fee. This uses exactly the DATE payload's injectivity at fixed request. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (hash : Digest L N D)

theorem one_nonce (m n : PluginNonce) (o u : Packet L N D) (i j : Fin 3)
    (h : key p m hash o i = key p n hash u j) : m = n := by
  fin_cases i <;> fin_cases j
  · exact congrArg Front.nonce (Address.holder.inj h).1
  · cases h
  · cases h
  · cases h
  · exact congrArg Front.nonce (Address.validity.inj h).1
  · cases h
  · cases h
  · cases h
  · exact congrArg DateRangePortStatement.nonce (p.date.payload_inj (Address.date.inj h)).1

variable (σ : Table L N D)

def Occupied (n : PluginNonce) : Prop :=
  ∃ o i, (σ (key p n hash o i)).isSome

theorem untouched (n : PluginNonce) (none : ¬ Occupied p hash σ n) (o : Packet L N D) :
    Fresh p n hash σ o := by
  intro i
  by_contra clash
  exact none ⟨o,i,Option.isSome_iff_ne_none.mpr clash⟩

theorem prior_fee {Nonce : Type} [Fintype Nonce] [SampleableType Nonce]
    (encode : Nonce → PluginNonce) (inj : Function.Injective encode)
    (q₁ : ℕ) (size : CacheSize σ q₁) :
    Pr{let n ← $ᵗ Nonce}[Occupied p hash σ (encode n)] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce := by
  classical
  obtain ⟨l,len,covered⟩ := size
  let hit (a : Address L N D) (n : Nonce) := ∃ o i, key p (encode n) hash o i = a
  have one (a : Address L N D) :
      Pr{let n ← $ᵗ Nonce}[hit a n] ≤ (1 : ℝ≥0∞) / Fintype.card Nonce := by
    rw [SampleableType.prEvent_uniformSample]
    refine ENNReal.div_le_div_right ?_ _
    norm_cast
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨o,i,hi⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨w,j,hj⟩ := (Finset.mem_filter.mp hv).2
    exact inj (one_nonce p hash _ _ o w i j (hi.trans hj.symm))
  calc
    _ ≤ Pr{let n ← $ᵗ Nonce}[∃ a ∈ l.toFinset, hit a n] := by
      refine prEvent_mono _ _ _ ?_
      rintro n ⟨o,i,h⟩
      exact ⟨_,List.mem_toFinset.mpr (covered _ h),o,i,rfl⟩
    _ ≤ ∑ a ∈ l.toFinset, Pr{let n ← $ᵗ Nonce}[hit a n] := prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _ ∈ l.toFinset, (1 : ℝ≥0∞) / Fintype.card Nonce :=
      Finset.sum_le_sum (fun a _ => one a)
    _ = (l.toFinset.card : ℝ≥0∞) / Fintype.card Nonce := by
      simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
    _ ≤ _ := ENNReal.div_le_div_right
      (by exact_mod_cast (List.toFinset_card_le l).trans len) _

/-- The charge for a fixed arbitrary prior cache may use just the
probability of actual contact on the original. -/
theorem contact_missing [DecidableEq (Address L N D)] (n : PluginNonce) (P : Prover L N D)
    (q : ℕ) (x : BLSScalar) (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    Pr{let r ← trial p n hash σ P q}[
      Accepted p n hash x r.1.1 ∧ ¬ Found p n hash r.1.1 r.1.2] ≤
      Pr{let z ← original p n hash σ P}[
        Accepted p n hash x z ∧ ¬ Fresh p n hash σ z.1] + loss q := by
  have law := (original_law p n hash σ P q bound).prEvent_eq
    (fun z => Accepted p n hash x z ∧ ¬ Fresh p n hash σ z.1)
  rw [prEvent_map] at law
  rw [← law]
  refine le_trans ?_ (add_le_add le_rfl (fresh_missing p n hash σ P q x bound))
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono
  intro r h
  by_cases f : Fresh p n hash σ r.1.1.1
  · exact .inr ⟨⟨h.1,f⟩,h.2⟩
  · exact .inl ⟨h.1,f⟩

end DeviceBinding.SharpVec.Replay

/-! Operational cutoff. The one initial run always occurs. A single
budget of t additional full executions covers the three sibling searches.
The projector erases all siblings on exhaustion, preserving the original
packet and the three verifier replies even when the keyed test fails. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
variable [DecidableEq (Address L N D)] (σ : Table L N D) (P : Prover L N D) (q : ℕ)
local notation "V" => setting p n hash
local notation "A" => augmented p n hash P
local notation "R" => full p n hash σ P q
local notation "T" => trial p n hash σ P q
open Socket.FirstAccepting.RunLimit

variable (t : ℕ)

noncomputable def cappedTrial : ProbComp (Saved L N D × ℕ) :=
  (fun r : Raw L N D × ℕ => (keep r.1,r.2)) <$>
    Trace.cappedReplay (V) slots (q+3) t (simulateQ (cacheFirst σ) A)

omit [DecidableEq (Address L N D)] in
theorem capped_budget :
    IsQueryBoundP (Trace.capped (V) slots (q+3) t)
      (fun a => a.isRight = true) (t+1) :=
  Trace.capped_budget (V) slots (q+3) t

theorem capped_law :
    cappedTrial p n hash σ P q t =ᵈ keepOriginal (t+1) <$> T := by
  let f : Raw L N D × ℕ → Saved L N D × ℕ := fun r => (keep r.1,r.2)
  have eq : (fun r : Raw L N D × ℕ => f (keepOriginal (t+1) r)) =
      (fun r : Raw L N D × ℕ => keepOriginal (t+1) (f r)) := by
    funext z
    by_cases h : t+1 < z.2
    · simp [f,keep,keepOriginal,h]
    · simp [f,keep,keepOriginal,h]
  have law := (Trace.capped_law (V) slots (q+3) t (simulateQ (cacheFirst σ) A)).map f
  rw [Functor.map_map, eq] at law
  rw [trial,Functor.map_map]
  exact law

theorem capped_original (bound : IsQueryBoundP P (fun a => a.isRight = true) q) :
    (fun r => r.1.1) <$> cappedTrial p n hash σ P q t =ᵈ original p n hash σ P := by
  have law := (capped_law p n hash σ P q t).map (fun r => r.1.1)
  have eq : (fun r : Saved L N D × ℕ => (keepOriginal (t+1) r).1.1) =
      fun r : Saved L N D × ℕ => r.1.1 := by
    funext z
    unfold keepOriginal
    split <;> rfl
  rw [Functor.map_map,eq] at law
  exact law.trans (original_law p n hash σ P q bound)

theorem capped_support {r} (mem : r ∈ support (cappedTrial p n hash σ P q t)) :
    r.2 ≤ t+1 := by
  rw [support_eq_of_evalDistEq (capped_law p n hash σ P q t),support_map] at mem
  obtain ⟨z,_,rfl⟩ := mem
  unfold keepOriginal
  split
  · exact le_rfl
  · exact Nat.le_of_not_gt (by assumption)

end DeviceBinding.SharpVec.Replay
