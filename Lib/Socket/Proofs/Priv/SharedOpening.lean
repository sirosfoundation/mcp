-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Honest

/-!
# Uniform openings shared by two proofs

One draw supplies the opening of the same public commitment to both proof entries. Reindexing
that draw by the public commitment leaves a conditional experiment at each commitment, with
separate fresh coins for the two proof attempts. The output retains the public commitment and
both first messages and responses, including an abort response. Both entries' fixed-challenge
hypotheses can be supplied by a uniform transcript image with a public observation map.
-/

open OracleComp OracleSpec

namespace Socket

variable {Coins Image View : Type}

/-- A fixed-challenge image gives the law of every public observation of it. The observation
map must account for the first message even when the response aborts. -/
theorem uniformTranscript_observe [SampleableType Coins]
    [SampleableType Image] (e : Coins ≃ Image) (observe : Image → View) :
    ((observe ∘ e) <$> ($ᵗ Coins)) =ᵈ (observe <$> ($ᵗ Image)) := by
  rw [comp_map]
  exact EvalDistEq.map (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective) observe

/-- Uniform opening coins can be replaced by the corresponding public commitment and its
inverse opening in the whole experiment. -/
theorem uniformOpening_bind [SampleableType Coins]
    [SampleableType Image] (e : Coins ≃ Image)
    (run : Image → Coins → ProbComp View) :
    (($ᵗ Coins) >>= fun o => run (e o) o) =ᵈ (($ᵗ Image) >>= fun p => run p (e.symm p)) := by
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective) _)
  simp only [bind_map_left, Equiv.symm_apply_apply]
  exact EvalDistEq.rfl

section Joint

variable {Pub SB SR WB WR AB AR TB TR CB CR ZB ZR PB PR : Type}
  {relB : SB → WB → Bool} {relR : SR → WR → Bool}
  (bbs : EntryProver SB WB AB TB CB ZB PB relB) (range : EntryProver SR WR AR TR CR ZR PR relR)
  (stmtB : Pub → SB) (stmtR : Pub → SR)

/-- Realise the local socket contract from a common transcript image at each public statement
and challenge. Witnesses may have different coin-to-transcript bijections. -/
theorem wiPerChallenge_of_uniformTranscript
    {Tape : SB → Type} {Transcript : SB → CB → Type}
    [∀ s, SampleableType (Tape s)] [∀ s c, SampleableType (Transcript s c)]
    (observe : (s : SB) → (c : CB) → Transcript s c → AB × Option ZB)
    (encode : (s : SB) → WB → (c : CB) → Tape s ≃ Transcript s c)
    (attempt : ∀ s w c, relB s w = true →
      bbs.attemptAt s w c =ᵈ ((observe s c ∘ encode s w c) <$> ($ᵗ Tape s))) :
    WIPerChallenge bbs := by
  intro s w w' hw hw' c
  have law (w : WB) (hw : relB s w = true) :
      bbs.attemptAt s w c =ᵈ (observe s c <$> ($ᵗ Transcript s c)) :=
    (attempt s w c hw).trans (uniformTranscript_observe (encode s w c) (observe s c))
  exact (law w hw).trans (law w' hw').symm

/-- Conditional on the public data, run both attempts with fresh independent local coins. The
caller supplies the two witnesses made from the same opening. -/
def jointAttemptAt (p : Pub) (wB : WB) (wR : WR) (cB : CB) (cR : CR) :
    ProbComp (Pub × (AB × Option ZB) × (AR × Option ZR)) := do
  let b ← bbs.attemptAt (stmtB p) wB cB
  let r ← range.attemptAt (stmtR p) wR cR
  pure (p, b, r)

/-- Two credentials have the same joint ideal law after drawing one shared commitment. An
opening may differ between the credentials even at the same public commitment. -/
theorem jointAttemptAt_sharedOpening {O₀ O₁ : Type}
    [SampleableType O₀] [SampleableType O₁]
    [SampleableType Pub]
    (e₀ : O₀ ≃ Pub) (e₁ : O₁ ≃ Pub)
    (wB₀ : O₀ → WB) (wR₀ : O₀ → WR) (wB₁ : O₁ → WB) (wR₁ : O₁ → WR)
    (validB₀ : ∀ o, relB (stmtB (e₀ o)) (wB₀ o) = true)
    (validR₀ : ∀ o, relR (stmtR (e₀ o)) (wR₀ o) = true)
    (validB₁ : ∀ o, relB (stmtB (e₁ o)) (wB₁ o) = true)
    (validR₁ : ∀ o, relR (stmtR (e₁ o)) (wR₁ o) = true)
    (wiB : WIPerChallenge bbs) (wiR : WIPerChallenge range) (cB : CB) (cR : CR) :
    (($ᵗ O₀) >>= fun o => jointAttemptAt bbs range stmtB stmtR (e₀ o) (wB₀ o) (wR₀ o) cB cR) =ᵈ
    (($ᵗ O₁) >>= fun o => jointAttemptAt bbs range stmtB stmtR (e₁ o) (wB₁ o) (wR₁ o) cB cR) := by
  refine (uniformOpening_bind e₀ (fun p o => jointAttemptAt bbs range stmtB stmtR p
    (wB₀ o) (wR₀ o) cB cR)).trans ?_
  refine EvalDistEq.trans ?_ (uniformOpening_bind e₁ (fun p o => jointAttemptAt bbs range stmtB stmtR p
    (wB₁ o) (wR₁ o) cB cR)).symm
  refine EvalDistEq.bind_right _ fun p => ?_
  unfold jointAttemptAt
  refine EvalDistEq.bind (wiB _ _ _ ?_ ?_ _) fun _ => ?_
  · simpa only [Equiv.apply_symm_apply] using validB₀ (e₀.symm p)
  · simpa only [Equiv.apply_symm_apply] using validB₁ (e₁.symm p)
  · refine EvalDistEq.bind_left (wiR _ _ _ ?_ ?_ _) _
    · simpa only [Equiv.apply_symm_apply] using validR₀ (e₀.symm p)
    · simpa only [Equiv.apply_symm_apply] using validR₁ (e₁.symm p)

end Joint

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}

/-- Discharge the public-data premise of S3 when the same visible data is assembled from a
uniform commitment. Each credential can have a different set of accepted openings. -/
theorem sharedOpening_public (h : Honest S) (req : h.Req) (c₀ c₁ : h.Cred)
    {O₀ O₁ Commitment : Type} [SampleableType O₀] [SampleableType O₁] [SampleableType Commitment]
    (opn₀ : O₀ → h.Opn) (opn₁ : O₁ → h.Opn) (e₀ : O₀ ≃ Commitment) (e₁ : O₁ ≃ Commitment)
    (publicData : Commitment → h.Pub)
    (sample₀ : h.sampleOpn c₀ =ᵈ (opn₀ <$> ($ᵗ O₀)))
    (sample₁ : h.sampleOpn c₁ =ᵈ (opn₁ <$> ($ᵗ O₁)))
    (pub₀ : h.pub req c₀ ∘ opn₀ = publicData ∘ e₀)
    (pub₁ : h.pub req c₁ ∘ opn₁ = publicData ∘ e₁) :
    (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁) := by
  have h₀ := EvalDistEq.map sample₀ (h.pub req c₀)
  have h₁ := EvalDistEq.map sample₁ (h.pub req c₁)
  rw [← comp_map, pub₀] at h₀
  rw [← comp_map, pub₁] at h₁
  exact h₀.trans ((uniformTranscript_observe e₀ publicData).trans
    ((uniformTranscript_observe e₁ publicData).symm.trans h₁.symm))

end Socket
