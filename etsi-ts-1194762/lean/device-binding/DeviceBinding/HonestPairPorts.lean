-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.HonestPairSchedule

/-! # Local evidence for the two tagged credential wallets

Both use the same DATE prover, opening relation and verifier. Only the
outer tag on the DATE payload varies. Each core proves its own response
and address equations. The BBS equations require a valid response,
whereas PS admits every wide reply on an eligible input.
-/

namespace DeviceBinding.DateComparison.HonestPair

open AcceptedTranscript AcceptedTranscript.G2 Star Socket Socket.Credential BbsVectorPrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {N L U D : ℕ} {Msg GT : Type}

/-- This check uses the opening of the selected commitment, at the exact
nonce and digest in the packet, for every DATE tape and every reply. -/
theorem dateLocal {H : Type} (tag : ByteArray → H)
    (cfg : DateRangePortConfig N) (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
    (op : BLSScalar × BLSScalar) (t : PSDate.Privacy.Board cfg) (b : FieldWord)
    (opens : Opens pg s.commitment op) (lo : cfg.lo ≤ op.1.val) (hi : op.1.val ≤ cfg.hi) :
    let π := dateProof cfg pg s cyclic op t (scalarAnswer b)
    let first := portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic)
      (dateWitness cfg op) t)
    (compactScalarWordFS (cfg.fs pg)).accepts s (π,b) b = true ∧
      tag (cfg.payload s ((cfg.fs pg).firstMsg s π)) = tag (cfg.payload s first) :=
  ⟨(compactScalarWordFS_accepts _ _ _ _).trans (dateProof_accepts cfg pg s cyclic op t
    (dateWitness_related cfg pg s cyclic op opens lo hi) b),
    congrArg (fun h => tag (cfg.payload s h)) (dateProof_first cfg pg s cyclic op t _)⟩

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

section Bbs
variable [DecidableEq GT] {C : BbsDate.Config L N Msg} (w : C.Prepared U)
    (ω : Fin 2 → FieldWord)
local notation "V" => BbsDate.setting (C.ports e) C.check

theorem bbsCore (valid : w.Valid ω) :
    Checked V 0 (w.reply ω,ω) (w.queries 0) (ω 0) := by
  have h := w.coreAccepts e ω valid
  exact ⟨(compactScalarWordFS_accepts
      (bbsPortFs (C.request w.packet.statement.nonce.val) (C.pairing e))
      w.packet.statement.fields (w.reply ω).bbs (ω 0)).trans h.1,
    Prod.ext rfl h.2,rfl⟩

theorem bbsDate :
    Checked V 1 (w.reply ω,ω) (w.queries 1) (ω 1) := by
  have h := dateLocal (fun a => ((1 : Fin 2),a)) C.date C.pg (C.dateView w.packet)
    w.cyclic w.opening w.tape (ω 1) w.atIndex.2 w.lower w.upper
  exact ⟨h.1,h.2,rfl⟩

end Bbs

section Ps
variable (C : PSDate.Config L N D Msg)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : PSDate.Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (t : C.Tape) (ω : Fin 2 → FieldWord)
local notation "Q" => C.queries w nonce digest t e cyclic
local notation "o" => C.answer w nonce digest t cyclic ω

theorem psCore (ok : C.Valid w e) :
    Checked (C.setting e) 0 o (Q 0) (ω 0) := by
  let c := C.coreStatement w nonce digest t
  have access : PS.Admitted e C.base C.pg c w.signature (C.fullVector w) t.opening :=
    ⟨ok.issued,rfl,rfl⟩
  refine ⟨(compactScalarWordFS_accepts (C.coreFs e) c (o).1.auth (ω 0)).trans ?_,
    congrArg (fun h => Sum.inl (c,h))
      (PS.agreed_first e _ _ _ t.offset t.mask access t.rerand.ne_zero (scalarAnswer (ω 0))),rfl⟩
  have nz : (o).1.auth.points.1 ≠ 0 :=
    (PS.blind_correct e C.base ok.issued t.rerand.ne_zero t.offset).1
  rw [CompactFS.accepts,Bool.and_eq_true]
  exact ⟨decide_eq_true nz,decide_eq_true (scalarAnswer_val (ω 0))⟩

theorem psDate (ok : C.Valid w e) :
    Checked (C.setting e) 1 o (Q 1) (ω 1) := by
  have h := dateLocal (Sum.inr : ByteArray → PSDate.Address GT L N D)
    C.date C.pg (C.dateStatement w nonce digest t) cyclic (C.openingAtDate w t)
    t.date (ω 1) rfl ok.lower ok.upper
  exact ⟨h.1,h.2,rfl⟩

end Ps
end DeviceBinding.DateComparison.HonestPair
