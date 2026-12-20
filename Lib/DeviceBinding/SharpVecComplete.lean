-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecWallet

/-! The holder shift cancels in the credential representation. The
disclosure equation and every commitment use the very same signed
vector. The existing DATE presentation uses the original selected coin. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
open SharpDate (date_readback date_accepts verifyDate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (r : Draw p)

local notation "F" => prepared p n hash w r
local notation "S" => Front.statement (prepared p n hash w r)
local notation "Q" => queries p n hash cyclic w r
local notation "A" => answer p n hash cyclic w r
local notation "W" => wallet p n hash cyclic w r

theorem represents_honest :
    representation S (secrets w r.t r.rho) = target S := by
  refine (represents _ _).mpr ⟨rfl,?_,rfl,rfl⟩
  change (r.t.r₂ : BLSScalar)⁻¹ • ((r.t.r₂ : BLSScalar) • numerator p.bases w) -
      sum p.bases w.value + r.t.shift • p.bases.holderBase =
        p.bases.constantPoint + (w.holder + r.t.shift) • p.bases.holderBase
  rw [inv_smul_smul₀ r.t.r₂.ne_zero,numerator,signedPoint,add_smul]
  abel

theorem projections :
    (F).disclosed = w.value ∘ p.layout.rev ∧
    (∀ i, Opens p.bases.pg ((F).points.commitments i)
      (w.value (p.layout.pos i),r.rho i)) ∧
    Opens p.bases.pg (F).dateView.commitment (opening p w r) := ⟨rfl,fun _ => rfl,rfl⟩

theorem responses (a b c : FieldWord) :
    holderFirst S (A a b c).holder = r.t.holderMask • p.bases.holderBase ∧
    firstMessage S (A a b c).validity = representation S r.t.mask ∧
    SharpDate.readKey p.date p.bases.pg (F).dateView (A a b c).date =
      SharpDate.dateKey p.date p.bases.pg (F).dateView cyclic (opening p w r) r.tape :=
  ⟨honest_holder_first S (w.holder + r.t.shift) r.t.holderMask (scalarAnswer a) rfl,
    honest_first S _ r.t.mask (scalarAnswer b) (represents_honest p n hash w r),
    date_readback _ _ _ _ _ _ _⟩

theorem readback (a b c : FieldWord) :
    readQueries p n hash (A a b c) = Q := by
  obtain ⟨ha,hb,hc⟩ := responses p n hash cyclic w r a b c
  funext i
  fin_cases i
  · exact congrArg (Address.holder F) ha
  · exact congrArg (Address.validity F) hb
  · exact congrArg Address.date hc

theorem complete (H : Address L N D → FieldWord) (x : BLSScalar)
    (ok : Ready p w x) (go : keep p w r.t r.rho = true) :
    verify p n hash H x (W H) = true := by
  have K := keyed p.bases x p.layout w r.t r.rho ok.issued
  obtain ⟨h,b,_⟩ := responses p n hash cyclic w r (H (Q 0)) (H (Q 1)) (H (Q 2))
  have pk : p.issuer ≠ 0 :=
    ne_of_eq_of_ne ok.setup.key (smul_ne_zero ok.setup.issuer ok.setup.issuerBase)
  have vk : keyedCheck p x (F).points = true :=
    decide_eq_true ⟨ok.setup.issuerBase,pk,ok.setup.key,K.2.2⟩
  change (((keyedCheck p x (F).points && keep p w r.t r.rho) &&
    (holderCompact S).accepts S (W H).holder
      (scalarAnswer (H (.holder F (holderFirst S (W H).holder)))) &&
    (compact S).accepts S (W H).validity
      (scalarAnswer (H (.validity F (firstMessage S (W H).validity))))) &&
    verifyDate p.date p.bases.pg (F).dateView (H ∘ Address.date) (W H).date) = true
  unfold wallet
  rw [h,b]
  simp only [Bool.and_eq_true,CompactFS.accepts]
  exact ⟨⟨⟨⟨vk,go⟩,decide_eq_true ok.setup.holderBase,decide_eq_true rfl⟩,
    decide_eq_true ⟨K.1,K.2.1⟩,decide_eq_true rfl⟩,
    date_accepts p.date p.bases.pg (F).dateView cyclic (opening p w r) r.tape
      (H ∘ Address.date) rfl ok.lower ok.upper⟩

end DeviceBinding.SharpVec.Honest
