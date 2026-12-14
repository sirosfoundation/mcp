-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import HonestFourXmdMarginal
import DeviceBinding.G2FourAccept
import DeviceBinding.G9PublicReplayCertificate

namespace DeviceBinding.AcceptedTranscript.G2
open AnonymousEnrollment.Search.Runtime.HonestXmd SharedShaReplay.AuxiliaryTransfer SharedShaReplay.AuxiliaryCommon
open G9 CanonicalFourSlot Socket OracleComp OracleSpec G1 SharedShaReplay SharedShaXmd
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {L N U k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k TomPoint cfg)
variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (bp : BlsG2) (digest : ByteArray → BindingDigest)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
variable (fits : cfg.bc ≤ 384)
local notation "B" => holderVerifierBase cfg base

namespace BbsMarginal
local notation "Count" => h.deviceContext.stmt.commitments.length
variable (K : Finset ByteArray)
local notation "WorldT" => BbsWorldDraw Count cfg.reps K
variable (init : SharedShaXmd.Cache) (G : BbsWorldDraw h.deviceContext.stmt.commitments.length cfg.reps K → ByteArray → Prefix128)
def extendSHA (z : WorldT) : ByteArray → BindingDigest :=
  fun addr => (init addr).getD (bbsPublicFunction z addr)

noncomputable def answerDraw : ProbComp (Key → FieldWord × h.DeviceReply) :=
  (fun z : WorldT =>
    publicWord (profile := .sharedBit) B (extendSHA h K init z) (G z) fits) <$> ($ᵗ WorldT)

/-- The first BBS address is computed from the actual typed announcements.
Only the ordered challenge bytes vary across tapes. -/
def firstPayload (c : BbsCoins U N) : ByteArray :=
  let a := BbsVectorPrivacy.first h.bbsStatement h.bbsWitness c.1 c.2
  bbsPortPayload h.request (h.bbsBuilder.build a) (firstPort a)

theorem physicalMarginal (cells : Count * cfg.reps ≤ 65536)
    (fresh0 : ∀ msg, init (b0Key msg bbsTag) = none)
    (fresh : ∀ seed round, init (blockKey seed round bbsTag) = none)
    (cover : ∀ c, AllQueriesSatisfy (tripleRead (firstPayload h c) bbsTag) (· ∈ K)) :
    UniformAtFirst h (answerDraw (base := base) h fits K init G) := by
  intro c
  unfold answerDraw
  erw [Functor.map_map]
  exact first_xmd_table (firstPayload h c) bbsTag init (fresh0 _) (fun x => fresh x 1)
    (fun x => fresh x 2) cells K (cover c)

/-- Change only the device's digest function. BBS, DATE, PM and the
public envelope digest are fixed by the preparation prefix. -/
def withDigest (H : ByteArray → BindingDigest) : FourEntryHolderConfig L N U k TomPoint cfg :=
  {h with deviceContext := {h.deviceContext with digest := H}
          deviceWitness := ⟨h.deviceWitness.m,h.deviceWitness.s,h.deviceWitness.d⟩}

theorem admittedAt (H : ByteArray → BindingDigest) (x : BLSScalar) (ad : h.Admitted x) :
    (withDigest h H).Admitted x := by
  rcases ad with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
  exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩,
    ⟨he.secretNonzero, he.limbed, he.bbsOpens, he.coordinates, he.bbsSpan, he.tomSpan⟩⟩

open ENNReal
def TailOK (H : ByteArray → BindingDigest) (δ : ℝ≥0∞) : Prop :=
  ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
    let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
    let α := zeroRepresentativeMass (h.deviceContext.message T) H
    (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ δ

/-- Average over one physical SHA extension. The same extension supplies
all XMD replies and device digests. Atypical signer tables are charged
as a joint event, without any conditioning on the acceptance event. -/
theorem physical_abort (cells : Count * cfg.reps ≤ 65536)
    (fresh0 : ∀ msg, init (b0Key msg bbsTag) = none)
    (fresh : ∀ seed round, init (blockKey seed round bbsTag) = none)
    (cover : ∀ c, AllQueriesSatisfy (tripleRead (firstPayload h c) bbsTag) (· ∈ K))
    (x : BLSScalar) (ad : h.Admitted x) (δ : ℝ≥0∞) :
    Pr{let z ← (($ᵗ WorldT) >>= fun a =>
      show ProbComp (Option h.Output × h.Cache) from (registeredReal (withDigest h (extendSHA h K init a))).run
        (fun j => some (publicWord (profile := .sharedBit) B (extendSHA h K init a) (G a) fits j)))}[z.1 = none] ≤
      bbsFirstAttemptLoss U N + bbsAttemptSamplerLoss U N +
      Pr{let a ← ($ᵗ WorldT)}[¬ TailOK h (extendSHA h K init a) δ] + remainingLoss h δ := by
  have cmp := stage_le h _ (physicalMarginal h fits K init G (base := base) cells fresh0 fresh cover) x ad
  unfold answerDraw at cmp
  erw [bind_map_left] at cmp
  let T := ($ᵗ WorldT)
  let H := extendSHA h K init
  let f := fun a : WorldT => fun j => some (publicWord (profile := .sharedBit) B (H a) (G a) fits j)
  let run : WorldT → ProbComp (Option h.Output × h.Cache) := fun a => (registeredReal (withDigest h (H a))).run (f a)
  let b := fun a => h.bbsWideStage.run (f a)
  let bad := fun a => ¬ TailOK h (H a) δ
  have split : Pr{let z ← T >>= run}[z.1 = none] ≤
      Pr{let z ← T >>= b}[z.1 = none] + Pr{let a ← T}[bad a] + remainingLoss h δ := by
    let fbad := fun a : WorldT => (pure a : ProbComp _)
    have outer := AnonymousEnrollment.MultiUser.DigestSigning.prEvent_bind_le_add T
      run (fun a => (fun z => (a,z)) <$> b a) (fun z => z.1 = none)
      (fun z => z.2.1 = none ∨ bad z.1) (remainingLoss h δ) (fun a => by
        rw [prEvent_map]
        by_cases ok : TailOK h (H a) δ
        · simp only [bad,ok,not_true_eq_false,or_false]
          exact registeredReal_abort_any (withDigest h (H a)) (f a) x (admittedAt h (H a) x ad) δ ok
        · simp [bad,ok]
          exact le_add_right (prEvent_le_one _))
    refine outer.trans (add_le_add ?_ le_rfl)
    conv_rhs => rhs; rw [← show (T >>= fbad) = T from bind_pure _]
    apply prEvent_bind_le_add_of_forall_le
    intro a
    rw [prEvent_map]
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (by by_cases hb : bad a <;> simp [fbad,hb]))
  exact split.trans (add_le_add (add_le_add cmp le_rfl) le_rfl)

end BbsMarginal
end DeviceBinding.AcceptedTranscript.G2
