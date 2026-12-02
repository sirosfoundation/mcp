-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLiveTape
import DeviceBinding.SigningObserved

/-! # Authentication of an enrolled device through the pair socket

The reduction runs a signing-aware presentation prover. Its original success
is measured with the original call log, while the named strong-signature game
retains every forwarded request, including requests made during replays. The
application supplies a deterministic conclusion for successful compatible pairs
at the enrolled key, including any concrete credential or binding alternatives. -/

namespace DeviceBinding.Signing
open OracleComp OracleSpec ENNReal Rewinding Star Socket

variable {F Msg Point : Type} [DecidableEq Msg] [Field F] [Fintype F]
    [AddCommGroup Point] [Module F Point]
variable {m : Nat} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
    [DecidableEq H] [Inhabited Chal] [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)
    (P : Point → OracleComp (WithSigner H Chal F Msg) Out)
    (xModOrder : Point → F) (G : Point) (hash : Msg → F) (secret : F)

/-- The probability of the named strong-forgery adversary, with a deterministic cap on
additional complete passes and its real external signing log. -/
noncomputable def cappedSigningAdvantage (q T : Nat) (fallback : Msg)
    (target : Out → Option (LateTarget Point Msg))
    (recover : Out → ((i : Fin m) → Proof i) → Option (Signature F)) : ℝ≥0∞ :=
  let client := firstAcceptingLiveSigningClient S P κ q T (fun _ r => target r.out.1)
    (fun raw => raw.bind (fun o => recover o.1.1 o.2))
  Pr{let z ← ((simulateQ (signingImpl xModOrder G hash secret)
    (lateForgeryReduction client fallback (secret • G))).run [])}[
    StrongWin xModOrder G (secret • G) hash z.2 z.1.1 z.1.2]

/-- An outcome with an extracted pair that exhibits an application-level break. -/
def pairBreak (bad : Out → ((i : Fin m) → Proof i) → Prop)
    (raw : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i))) : Prop :=
  ∃ o π, raw = some (o,π) ∧ bad o.1 π

/-- Quantitative security against one live randomized signer. The local hypothesis is
only a pointwise fact on the returned compatible proofs. All probability and runtime
comparisons use the same physical signing and replay experiment. -/
theorem liveDeviceAuthentication (mult ell q T per M : Nat) (hG : G ≠ 0) (hT : 0 < T)
    (hm : HashMult S mult) (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ell)
    (hq : IsQueryBoundP (P (secret • G)) (fun t => isChallenge t = true) q)
    (hp : IsQueryBoundP (P (secret • G)) (fun t => t.isRight = true) per)
    (hNonces : ∀ msg, M ≤ Fintype.card ↥(usableNonces xModOrder G secret (hash msg)))
    (fallback : Msg) (W : Out × Log F Msg → Prop) (bad : Out → ((i : Fin m) → Proof i) → Prop)
    (target : Out → Option (LateTarget Point Msg))
    (recover : Out → ((i : Fin m) → Proof i) → Option (Signature F))
    (localProof : ∀ o π log full, S.ok o = true → W (o,log) → CompatPairs S κ o π →
      LateOriginalWin xModOrder G (secret • G) hash ⟨target o, recover o π, log, full⟩ ∨ bad o π) :
    let pv := P (secret • G)
    let verify := deviceRun xModOrder G hash secret (signingVerify S pv q W)
    let extract := deviceRun xModOrder G hash secret (signingExtract S κ pv q)
    Pr{let b ← verify}[b = true] ≤ (mult * (q+m) * ell : ℝ≥0∞) / Fintype.card Chal +
      Pr{let z ← extract}[pairBreak bad z.1] +
      cappedSigningAdvantage S κ P xModOrder G hash secret q T fallback target recover +
      (T*per : ℕ) * (2 / (M : ℝ≥0∞)) + (1 + (mult * (q+m) : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  let set := loggedSetting (Log := Log F Msg) S
  let pv := P (secret • G)
  let verify := deviceRun xModOrder G hash secret (signingVerify S pv q W)
  let extract := deviceRun xModOrder G hash secret (signingExtract S κ pv q)
  let B := m * (Fintype.card Chal - 1)
  have hB : m * (Fintype.card Chal - 1) ≤ B+T := Nat.le_add_right _ _
  let pass := signedStarPass S P q
  let tgt := fun (_ : Fin (q+m) → Chal) (r : RunOut m q (Out × Log F Msg)) => target r.out.1
  let getSig := fun raw : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i)) =>
    raw.bind (fun o => recover o.1.1 o.2)
  let attempt := observedSigningAttempt set κ xModOrder G hash secret q (B+T) initSigningTape pass tgt getSig
  let win := fun (raw : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i))) =>
    ∃ o π, raw = some (o,π) ∧ S.ok o.1 = true ∧ W o ∧ CompatPairs S κ o.1 π
  have hRaw : (fun z => (z.2.raw,z.2.runs)) <$> attempt = extract := by
    rw [observedSigningAttempt_raw set κ xModOrder G hash secret q (B+T) initSigningTape pass tgt getSig hB]
    unfold directFirstAcceptingSignedRaw initSigningTape
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    simpa only [deviceRun, extract, Functor.map_map] using congrArg (fun p => Prod.fst <$> p)
      (directFirstAcceptingSignedOutput_eq S P κ xModOrder G hash secret q)
  have hfa := liveSigning_firstAccepting xModOrder G hash secret S κ pv q W mult ell hm hκ hq
  have hmean : expectedCompleteRuns (directFirstAcceptingSignedCount xModOrder G hash secret set κ q
      initSigningTape pass) ≤ 1 + (mult * (q+m) : ℝ≥0∞) := by
    rw [directFirstAcceptingSignedCount_eq S P κ xModOrder G hash secret q]
    have he := expectedCompleteRuns_map extract
    simp only [extract, deviceRun, Functor.map_map] at he
    exact he ▸ hfa.2
  have bounds := firstAcceptingAuthentication_le set κ xModOrder G hash secret hG fallback mult q T B per M hT
    initSigningTape pass tgt getSig (fun c memo => signedStarPass_budget S P q (secret • G) per hp c memo)
    hNonces hB hmean verify (· = true) attempt (fun z => win z.2.raw) (fun z => pairBreak bad z.2.raw)
    ((mult * (q+m) * ell : ℝ≥0∞) / Fintype.card Chal)
    (observedSigningAttempt_full set κ xModOrder G hash secret q (B+T) initSigningTape pass tgt getSig hB)
  have hs : Pr{let b ← verify}[b = true] - (mult * (q+m) * ell : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← attempt}[win z.2.raw] := by
    have he : Pr{let z ← extract}[win z.1] = Pr{let z ← attempt}[win z.2.raw] := by
      rw [← hRaw]; simp only [prEvent_norm]
    exact hfa.1.trans_eq he
  have hlocal : ∀ z ∈ support attempt, win z.2.raw → LateOriginalWin xModOrder G (secret • G) hash z.1 ∨ pairBreak bad z.2.raw := by
    intro z hz hwin
    obtain ⟨o,π,hraw,hok,hw,hpairs⟩ := hwin
    obtain ⟨hl,hr⟩ := observedSigningAttempt_supported set κ xModOrder G hash secret q (B+T) initSigningTape pass tgt getSig z hz
    have hb := observedFirstAccepting_keeps_base set κ xModOrder G hash secret q (B+T) initSigningTape pass z.2 hr o π hraw
    have hlog : z.2.primary.out.2 = z.2.originalLog := by
      have hmemb := hr
      simp only [observedFirstAcceptingRun, initSigningTape, simulateQ_pure, StateT.run_pure, pure_bind,
        mem_support_bind_iff, support_map, Set.mem_image] at hmemb
      obtain ⟨centre, _, ⟨base,memo,orig⟩, hbase, cursor, _, row, _, eq⟩ := hmemb
      have h := signedStarOriginal_log S P xModOrder G hash secret q centre (base,memo,orig) hbase
      rw [← eq]
      exact h
    have hsig := ObservedFirstAccepting.late_signature_of_raw_some tgt getSig z.2 o π hraw
    have hpacked : z.1 = ⟨target o.1, recover o.1 π, o.2, z.2.allLog⟩ := by
      rw [hl]
      unfold ObservedFirstAccepting.late
      congr 1
      · exact (congrArg (fun x => target x.1) hb).symm
      · exact ((congrArg Prod.snd hb).trans hlog).symm
    rcases localProof o.1 π o.2 z.2.allLog hok hw hpairs with h | h
    · exact Or.inl (hpacked ▸ h)
    · exact Or.inr ⟨o,π,hraw,h⟩
  have bound := bounds hs hlocal
  have hb : Pr{let z ← attempt}[pairBreak bad z.2.raw] = Pr{let z ← extract}[pairBreak bad z.1] := by
    rw [← hRaw]; simp only [prEvent_norm]
  rw [hb] at bound
  exact bound

end DeviceBinding.Signing
