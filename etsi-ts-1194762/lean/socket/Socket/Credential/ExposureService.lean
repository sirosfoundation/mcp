-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ExposureRounds

/-! Enroll once and expose only a public resumption state. Issuance refusal, a skipped round and a failed presentation are distinguishable. -/

namespace Socket.Credential.Exposure
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {H V N O S D E : Type} [DecidableEq H] [SampleableType V]

abbrev History (E S H V N O : Type) := List E × Trace S H V N O

variable (draw : ProbComp D) (issue : D → Option E)
    (real : E → Call H V N O) (sim : Call H V N O)
    (a : Plan S H V N O) (notify : S → Bool → S) (s : S) (t : Cache H V)

def project (u : Option E) (z : Trace S H V N O) :
    History E S H V N O × S × Cache H V := ((u.toList,z),z.2)

noncomputable def service : ProbComp (History E S H V N O × S × Cache H V) := do
  let d ← draw
  match issue d with
  | none => pure (project none ([],notify s true,t))
  | some e => project (some e) <$> play (real e) a (notify s false) t

noncomputable def publicRun (deny : ProbComp Bool) : ProbComp (S × Cache H V) := do
  let stopped ← deny
  if stopped then pure (notify s true,t)
  else Prod.snd <$> play sim a (notify s false) t

theorem serviceSize (g n : ℕ) (sz : CacheSize t n)
    (growth : ∀ d e, issue d = some e → Growth (real e) g)
    {z} (hz : z ∈ support (service draw issue real a notify s t)) :
    z.2 = z.1.2.2 ∧ CacheSize z.2.2 (n + reads a + g*a.length) ∧
    ∃ d ∈ support draw, z.1.1 = (issue d).toList ∧
      (issue d = none → z.1.2 = ([],notify s true,t)) := by
  rw [service,mem_support_bind_iff] at hz
  obtain ⟨d,hd,hz⟩ := hz
  cases h : issue d with
  | none =>
    simp only [h,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨rfl,sz.mono (by omega),d,hd,by rw [h];rfl,fun _ => rfl⟩
  | some e =>
    simp only [h,support_map] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact ⟨rfl,size _ g (growth d e h) a _ t n sz hu,d,hd,by rw [h];rfl,by simp [h]⟩

/-- Only the rejection bit needs a public law. The same credential
is used for all rounds on the success branch. -/
theorem continuation (deny : ProbComp Bool)
    (flag : ((fun d => (issue d).isNone) <$> draw) =ᵈ deny)
    (loss : ℕ → ℝ≥0∞) (g n : ℕ) (sz : CacheSize t n)
    (growth : ∀ d e, issue d = some e → Growth (real e) g)
    (single : ∀ d e, issue d = some e → ∀ i u m, CacheSize u m →
      Session.tv (real e i u) (sim i u) ≤ loss m) :
    Session.tv (Prod.snd <$> service draw issue real a notify s t)
      (publicRun sim a notify s t deny) ≤ charge loss g a n := by
  let : MeasurableSpace (S × Cache H V) := ⊤
  have E := flag.bind_left (fun stopped => if stopped then pure (notify s true,t)
    else Prod.snd <$> play sim a (notify s false) t)
  unfold publicRun
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl E.symm,service,map_bind,bind_map_left]
  refine (Session.weighted draw draw _ _ (fun _ => charge loss g a n) ?_).trans ?_
  · intro d _
    cases h : issue d with
    | none => simp [project,Session.same]
    | some e =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false,Functor.map_map]
      exact (Independent.distance_map Prod.snd _ _).trans
        (adaptive (real e) sim loss g (single d e h) (growth d e h) a _ t n sz)
  · rw [Session.same,zero_add]
    exact Session.average_le _ _ (fun _ _ => le_rfl)

omit [DecidableEq H] [SampleableType V] in
theorem liftCall (f h : N → Cache H V → ProbComp (Result H V O)) (loss : ℕ → ℝ≥0∞)
    (one : ∀ i t n, CacheSize t n → Session.tv (f i t) (h i t) ≤ loss n)
    (i : Option N) (u : Cache H V) (m : ℕ) (hu : CacheSize u m) :
    Session.tv (serve f i u) (serve h i u) ≤ loss m := by
  cases i with
  | none => simp [serve,Session.same]
  | some i =>
    exact (Independent.distance_map (fun z : Result H V O => (some (z.1,z.2.1),z.2.2))
      _ _).trans (one i u m hu)

end Socket.Credential.Exposure
