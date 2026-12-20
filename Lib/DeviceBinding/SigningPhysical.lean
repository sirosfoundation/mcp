-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningPosition
import DeviceBinding.SigningTape

/-! # First-accepting extraction with a live randomized signing oracle

The complete signer-aware prover runs for every Star lookup, with a private tape
shared across replays and a fresh signing ordinal for each run. Private sampling
of a reply table is used only in the equality of distributions. The live
evaluator communicates with one signer on the first visit to each addressed call.
-/

namespace DeviceBinding.Signing
open OracleComp OracleSpec ENNReal Rewinding Star Socket

variable {F Msg Point : Type} [DecidableEq Msg] [Field F] [Fintype F]
    [AddCommGroup Point] [Module F Point]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (dKey : F)

/-- The caller sees its own complete output, with one external signing log kept by the challenger. -/
noncomputable def deviceRun {A : Type} (pc : OracleComp (Table.ReplySpec F Msg) A) : ProbComp A :=
  (fun z => z.1.1) <$> Table.live xModOrder G hash dKey pc (fun _ => none) []

private def fullReply (c : SigningCache F Msg) (k : ℕ × Msg) : Option (Signature F) := (c k).getD none

private theorem specifiedKeys {A : Type} (pc : OracleComp (Table.ReplySpec F Msg) A)
    (keys : List (Nat × Msg)) (hc : IsQueryBoundP pc (fun t => Table.outside keys t = true) 0) :
    deviceRun xModOrder G hash dKey pc =ᵈ (Table.prefill (Table.drawAt xModOrder G hash dKey) keys
      (fun _ => none) >>= fun c => simulateQ (Table.fixed (fullReply c)) pc) := by
  rw [deviceRun, Table.live_output]
  exact (Table.fixedTable _ pc keys none hc).symm

omit [Field F] in
private theorem commonKeys {A B : Type} (u : OracleComp (Table.ReplySpec F Msg) A)
    (v : OracleComp (Table.ReplySpec F Msg) B) : ∃ keys : List (Nat × Msg),
    IsQueryBoundP u (fun t => Table.outside keys t = true) 0 ∧
    IsQueryBoundP v (fun t => Table.outside keys t = true) 0 := by
  obtain ⟨ku,hu⟩ := Table.finiteKeys u
  obtain ⟨kv,hv⟩ := Table.finiteKeys v
  exact ⟨ku ++ kv, IsQueryBoundP.of_imp (fun t => by cases t <;> simp [Table.outside]; tauto) hu,
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [Table.outside]) hv⟩

variable {m : Nat} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
    [DecidableEq H] [Inhabited Chal] [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)
    (P : OracleComp (WithSigner H Chal F Msg) Out) (q : Nat)

/-- Original execution with a uniform positional oracle and the per-run log predicate. -/
noncomputable def signingVerify (W : Out × Log F Msg → Prop) : OracleComp (Table.ReplySpec F Msg) Bool := do
  let c ← simulateQ coinsOpen ($ᵗ (Fin (q+m) → Chal))
  let r ← signedPosRun S P q c
  pure (accRun (restrictS (loggedSetting S) W) c r)

/-- The original first-accepting search, driven by live positional passes. -/
noncomputable def signingExtract := fixedTapeSchedule (signedPosRun S P q)
  (FirstAccepting.alg (loggedSetting S) κ q)

omit [DecidableEq Msg] [Field F] [Fintype F] in
private theorem fixed_extract (tab : Nat × Msg → Option (Signature F)) :
    simulateQ (Table.fixed tab) (signingExtract S κ P q) =
      FirstAccepting.extract (loggedSetting S) κ q (fixedSignerProver tab P) := by
  simp only [signingExtract, fixedTapeSchedule_fixed, signedPosRun_fixed, FirstAccepting.extract]

omit [DecidableEq H] [Inhabited Chal] [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
      [DecidableEq Msg] [Field F] [Fintype F] in
private theorem socketBudget (tab : Nat × Msg → Option (Signature F))
    (hq : IsQueryBoundP P (fun t => isChallenge t = true) q) :
    IsQueryBoundP (fixedSignerProver tab P) (· matches .inr _) q :=
  IsQueryBoundP.of_imp (fun t => by cases t <;> simp) (fixedSignerProver_bound tab P q hq)

omit [DecidableEq Msg] [Field F] [Fintype F] in
private theorem fixed_verify (W : Out × Log F Msg → Prop) (tab : Nat × Msg → Option (Signature F))
    (hq : IsQueryBoundP P (fun t => isChallenge t = true) q) :
    Pr{let b ← (simulateQ (Table.fixed tab) (signingVerify S P q W))}[b = true] =
      Pr{let b ← starVerifyProb (restrictS (loggedSetting S) W) (fixedSignerProver tab P)}[b = true] := by
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
  rw [(starVerifyProb_evalDistEq _ _).prEvent_eq]
  have h := posRunFaithful (restrictS (loggedSetting S) W) (fixedSignerProver tab P) q
    (socketBudget P q tab hq)
  calc
    _ = Pr{let cr ← (do let c ← $ᵗ (Fin (q + m) → Chal)
                         let r ← posRun (restrictS (loggedSetting S) W) (fixedSignerProver tab P) q c
                         pure (c,r))}[accRun (restrictS (loggedSetting S) W) cr.1 cr.2 = true] := by
      simp only [signingVerify, simulateQ_bind, fixed_coins, simulateQ_map, signedPosRun_fixed, prEvent_norm]
      rfl
    _ = _ := h

/-- The signer may be queried throughout every pass. The original-run predicate sees the
chronological signing log recorded in the base pass. Both bounds concern the very same
live signer and extractor, with all complete pass attempts counted. -/
theorem liveSigning_firstAccepting (W : Out × Log F Msg → Prop) (mult ell : Nat)
    (hm : HashMult S mult) (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ell)
    (hq : IsQueryBoundP P (fun t => isChallenge t = true) q) :
    let liveVerify := deviceRun xModOrder G hash dKey (signingVerify S P q W)
    let liveExtract := deviceRun xModOrder G hash dKey (signingExtract S κ P q)
    (Pr{let b ← liveVerify}[b = true] - (mult * (q+m) * ell : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← liveExtract}[∃ o p, z.1 = some (o,p) ∧ S.ok o.1 = true ∧ W o ∧ CompatPairs S κ o.1 p]) ∧
      expRuns liveExtract ≤ 1 + (mult * (q+m) : ℝ≥0∞) := by
  obtain ⟨keys,hV,hE⟩ := commonKeys (signingVerify S P q W) (signingExtract S κ P q)
  let ensemble := Table.prefill (Table.drawAt xModOrder G hash dKey) keys (fun _ => none)
  let prover := fun c : SigningCache F Msg => fixedSignerProver (fullReply c) P
  let sett := loggedSetting (Log := Log F Msg) S
  let extract := deviceRun xModOrder G hash dKey (signingExtract S κ P q)
  let verify := deviceRun xModOrder G hash dKey (signingVerify S P q W)
  let untag := fun z : (SigningCache F Msg × Option ((Out × Log F Msg) × ((i : Fin m) → Proof i))) × Nat =>
    (z.1.2,z.2)
  have he : extract =ᵈ (untag <$> averageFirstAccepting sett κ q ensemble prover) := by
    refine (specifiedKeys xModOrder G hash dKey (signingExtract S κ P q) keys hE).trans ?_
    simp only [averageFirstAccepting, map_bind, Functor.map_map, fixed_extract]
    apply EvalDistEq.bind_right
    intro c
    change FirstAccepting.extract sett κ q (prover c) =ᵈ (id <$> FirstAccepting.extract sett κ q (prover c))
    rw [id_map]
  have hv : Pr{let b ← verify}[b = true] =
      Pr{let b ← averageStarVerify sett ensemble prover (fun _ => W)}[b = true] := by
    rw [(specifiedKeys xModOrder G hash dKey _ keys hV).prEvent_eq]
    unfold averageStarVerify
    exact prEvent_bind_congr ensemble _ _ (· = true) (· = true)
      (fun c => fixed_verify S P q W (fullReply c) hq)
  have h := firstAccepting_average sett κ q ensemble prover (fun _ => W) mult ell
    (loggedSetting_hashMult S hm) hκ (fun c _ => socketBudget P q (fullReply c) hq)
  constructor
  · change Pr{let b ← verify}[b = true] - _ ≤ Pr{let z ← extract}[_]
    rw [hv, he.prEvent_eq]
    simpa only [prEvent_norm, untag, sett, loggedSetting_compatPairs, loggedSetting_ok] using h.1
  · change expRuns extract ≤ _
    rw [expRuns_eq_expectedCalls, expectedCalls_eq_of_evalDistEq he]
    have heCost := expectedCalls_map_output Prod.snd (averageFirstAccepting sett κ q ensemble prover)
    rw [show expectedCalls (untag <$> averageFirstAccepting sett κ q ensemble prover) = _ from heCost]
    simpa only [← expRuns_eq_expectedCalls] using h.2

end DeviceBinding.Signing
