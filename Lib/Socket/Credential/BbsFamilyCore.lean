-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Bbs
import Socket.Credential.FamilyNative

/-! Project the BBS authentication guarantee before any predicate is installed.
Both issuer exceptions survive this conversion. -/

namespace Socket.Credential.Bbs
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ}
  [Field F] [AddCommGroup G] [Module F G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I)

variable (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)
  (disclosed : Out → List (Fin L × Msg))

local notation "Y" => adapter X enc admitRaw disclosed

theorem coreOnly (hcore : X.CoreSound)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) :
    Blocks.PairCore (Y) := by
  refine ⟨hdom,?_⟩
  · intro k o π ok key pair
    have hc := hcore k (S.stmt 0 o) (S.proof 0 o) π key pair
    change (Y).frame.CoreHolds k o (fromCore X (X.coreRes o π))
    change coreHolds _ _ _ _ _ _ _ _ (X.coreRes o π) at hc
    cases e : X.coreRes o π with
    | key v => rw [e] at hc; exact hc
    | genRel v => rw [e] at hc; exact hc
    | sig ops m a b =>
      rw [e] at hc
      obtain ⟨opens,values,disc,auth⟩ := (show _ ∧ _ ∧ _ ∧ _ from hc)
      refine ⟨opens, values, ?_, auth⟩
      intro u hu
      exact disc (u.1,enc u.2) (by rw [hdisc o ok]; exact List.mem_map_of_mem hu)

end Socket.Credential.Bbs
