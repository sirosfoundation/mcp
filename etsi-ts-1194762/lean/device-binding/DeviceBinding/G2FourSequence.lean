-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2ScalarSlots

/-! # Sequential honest attempts and their reached oracle states -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.AcceptedTranscript.G2

open Socket CanonicalFourSlot

variable {B D P E Device : Type}

/-- BBS can abort, DATE returns a proof, and PM and device can abort. The four
procedures share the same state, including on an unsuccessful return. -/
def fourStages (bbs : ScalarRun Device (Option B)) (date : B → ScalarRun Device D)
    (pm : B → D → ScalarRun Device (Option P))
    (device : B → D → P → ScalarRun Device (Option E)) :
    ScalarRun Device (Option (B × D × P × E)) := fun start => do
  let (ob,c₁) ← bbs.run start
  let some b := ob | return (none,c₁)
  let (d,c₂) ← (date b).run c₁
  let (op,c₃) ← (pm b d).run c₂
  let some p := op | return (none,c₃)
  let (oe,c₄) ← (device b d p).run c₃
  return (oe.map (fun e => (b,d,p,e)),c₄)

/-- A returned tuple comes from those four actual runs in sequence. -/
theorem fourStages_some (bbs : ScalarRun Device (Option B)) (date : B → ScalarRun Device D)
    (pm : B → D → ScalarRun Device (Option P)) (device : B → D → P → ScalarRun Device (Option E))
    (start finish : Cache Key (FieldWord × Device)) (b : B) (d : D) (p : P) (e : E)
    (h : (some (b,d,p,e),finish) ∈ support ((fourStages bbs date pm device).run start)) :
    ∃ c₁ c₂ c₃, (some b,c₁) ∈ support (bbs.run start) ∧ (d,c₂) ∈ support ((date b).run c₁) ∧
      (some p,c₃) ∈ support ((pm b d).run c₂) ∧ (some e,finish) ∈ support ((device b d p).run c₃) := by
  change _ ∈ support (bbs.run start >>= _) at h
  rw [mem_support_bind_iff] at h
  obtain ⟨⟨_ | b',c₁⟩, hb, rest⟩ := h
  · simp at rest
  · simp only [mem_support_bind_iff] at rest
    obtain ⟨⟨d',c₂⟩, hd, rest⟩ := rest
    obtain ⟨⟨_ | p',c₃⟩, hp, rest⟩ := rest
    · simp at rest
    · rw [mem_support_bind_iff] at rest
      obtain ⟨⟨_ | e',c₄⟩, he, rest⟩ := rest
      · simp at rest
      · simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at rest
        obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩ := rest
        exact ⟨c₁,c₂,c₃,hb,hd,hp,he⟩

/-- Average failure charges BBS once at the initial cache, then only the
states reached by successful earlier stages. No independence of stages is
required. DATE is total on its admitted inputs. -/
theorem fourStages_abort_le (bbs : ScalarRun Device (Option B)) (date : B → ScalarRun Device D)
    (pm : B → D → ScalarRun Device (Option P)) (device : B → D → P → ScalarRun Device (Option E))
    (start : Cache Key (FieldWord × Device)) (δB δP δE : ℝ≥0∞)
    (hB : Pr{let z ← bbs.run start}[z.1 = none] ≤ δB)
    (hP : ∀ b c₁, (some b,c₁) ∈ support (bbs.run start) →
      ∀ d c₂, (d,c₂) ∈ support ((date b).run c₁) → Pr{let z ← (pm b d).run c₂}[z.1 = none] ≤ δP)
    (hE : ∀ b c₁, (some b,c₁) ∈ support (bbs.run start) →
      ∀ d c₂, (d,c₂) ∈ support ((date b).run c₁) →
      ∀ p c₃, (some p,c₃) ∈ support ((pm b d).run c₂) →
        Pr{let z ← (device b d p).run c₃}[z.1 = none] ≤ δE) :
    Pr{let z ← (fourStages bbs date pm device).run start}[z.1 = none] ≤ δB + (δP + δE) := by
  unfold fourStages StateT.run
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.1 = none) _ (ε := δP + δE) ?_).trans
    (add_le_add hB le_rfl)
  rintro ⟨_ | b,c₁⟩ hb good
  · exact (good rfl).elim
  · apply Socket.prEvent_bind_le_of_support
    rintro ⟨d,c₂⟩ hd
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.1 = none) _ (ε := δE) ?_).trans
      (add_le_add (hP b c₁ hb d c₂ hd) le_rfl)
    rintro ⟨_ | p,c₃⟩ hp good
    · exact (good rfl).elim
    · have eq := prEvent_bind_congr ((device b d p).run c₃)
          (fun z => pure (z.1.map (fun e => (b,d,p,e)),z.2))
          pure (fun z => z.1 = none) (fun z => z.1 = none) (by
            rintro ⟨_ | e,c₄⟩ <;> simp)
      simpa only [bind_pure] using eq.le.trans (by
        simpa only [bind_pure] using hE b c₁ hb d c₂ hd p c₃ hp)

end DeviceBinding.AcceptedTranscript.G2
