-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateAdmissibleInterval
import Socket.Proofs.Priv.BbsDateUniformOpeningPrivacy
import Socket.Proofs.Priv.BbsDateOctetSampler

/-! # The admissible packed-date request and 48-octet joint presentation -/
set_option exponentiation.threshold 512
open OracleComp OracleSpec ENNReal
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n
local notation "Cred" => Credential F G u n

/-- Each adaptive presentation call samples 48 uniform bytes per scalar. The
admissibility test, public metadata, and direct oracle access are the same in
both worlds. The observer sees the compact proofs and the public commitment. -/
noncomputable def octetUnlinkWorld (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r]
    (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out) (side : Bool) : ProbComp Bool := do
  let ((pairs,s), σ) ← (simulateQ roImpl A.choose).run (fun _ => none)
  observeHolder (selectedOffer P pairs side) (fun c => wordHolder true P c codec (octetResidue r)) (A.guess s) σ

theorem octetUnlinkWorld_eq (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r]
    (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out) (side : Bool) :
    octetUnlinkWorld P codec A side =ᵈ wordUnlinkWorld P codec A side := by
  unfold octetUnlinkWorld wordUnlinkWorld
  refine EvalDistEq.bind_right _ fun ⟨⟨pairs,s⟩,σ⟩ => ?_
  let offer := selectedOffer P pairs side
  let bytes := fun c => wordHolder true P c codec (octetResidue r)
  let words := fun c => wordHolder true P c codec (wordResidue <$> ($ᵗ Fin (2 ^ 384)))
  have he := OracleObservation.simulate (withHolder (provided offer bytes))
      (withHolder (provided offer words)) (fun t => ?_) (A.guess s)
  · simpa only [observeHolder,bind_pure,offer,bytes,words] using he pure σ
  · rcases t with _ | q
    · exact fun _ _ => EvalDistEq.rfl
    · unfold withHolder provided
      refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun oc => ?_
      cases oc with
      | none => exact fun _ _ => EvalDistEq.rfl
      | some c => exact octetHolder_equiv P c codec true

theorem octetHolder_unlinkability [SampleableType (Nonzero F)] [SampleableType G] [SampleableType (Nonzero G)]
    (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F)
    (A : UnlAdv H F Unit Cred Out) (qp : ℕ) (hq : ∀ s, IsQueryBoundP (A.guess s) (· matches .inr _) qp) :
    ENNReal.absDiff (Pr{let b ← octetUnlinkWorld P codec A false}[b = true])
      (Pr{let b ← octetUnlinkWorld P codec A true}[b = true]) ≤
      2 * (qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹)) := by
  rw [(octetUnlinkWorld_eq P codec A false).prEvent_eq (· = true),
      (octetUnlinkWorld_eq P codec A true).prEvent_eq (· = true)]
  exact wordHolder_unlinkability_uniformOpening P hr codec A qp hq

section Packed
variable {r : ℕ} [Fact r.Prime] [NeZero r]
variable {Group KeyGroup : Type} [AddCommGroup Group] [Module (ZMod r) Group]
    [AddCommGroup KeyGroup] [Module (ZMod r) KeyGroup]
variable [DecidableEq Group] [SampleableType (Nonzero (ZMod r))] [SampleableType (Nonzero Group)]

/-- An issued credential with an in-window signed date and an accepted public
request. The holder samples actual bytes, and the verifier rereads the same ROM.
The window includes both endpoints. -/
theorem packedDate_octet_verifier_failure_le (hchar : 2 ^ 32 ≤ r) (hr : r ≤ 2 ^ 256)
    (req : PackedDateRequest) (minWindow : ℕ) (hWindow : req.WindowAccepted minWindow)
    (core : Statement (ZMod r) Group KeyGroup u) (hY : core.Y₁ ≠ 0)
    (w : Witness (ZMod r) Group u) (issued : Issued core w)
    (m : ℤ) (hlo : (req.lo : ℤ) ≤ m) (hhi : m ≤ (req.hi : ℤ))
    (hMessage : w.msg core.index = (m : ZMod r))
    [DecidableEq (Address (ZMod r) Group KeyGroup u (intervalLast req.width))] :
    let P := intervalParameters hchar req hWindow.1 core hY
    let cred := intervalCredential req m w
    Pr{let z ← ((simulateQ roImpl (checkedWords P cred (ZMod.finEquiv r).toEquiv (octetResidue r))).run
      (fun _ => none))}[z.1.2 = false] ≤ ((u + 9 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ +
        scalarBudget u (intervalLast req.width) * (2 ^ 128 : ℝ≥0∞)⁻¹ :=
  octetZModHolder_verifier_failure_le _ _ (intervalCredential_valid hchar req hWindow.1 core hY w issued m hlo hhi hMessage) hr

end Packed
end Socket.BbsDate.Profile
