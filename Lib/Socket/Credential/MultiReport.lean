-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceReportClient

/-! Project any real two-stage prefix to the combined issuer report, carrying
the unmodified entitled log. The second stage sees the terminal state only. -/
namespace Socket.Credential.MultiUser
open OracleComp OracleSpec ENNReal
open Star FirstAccepting Rewinding

variable {F G Msg H Chal Out B Z : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (q₂ : ℕ) (key : I.Key) (path : ProbComp Z)
  (seen : Z → B) (terminal : Z → A.St × Cache H Chal) (rows : Z → List (Fin L → Msg))
open Pair.Service


theorem projectedRisk :
    Report.risk X A ((fun z => (key,seen z,(terminal z).1,(terminal z).2,rows z)) <$> path) q₂ =
      Pr{let w ← (path >>= fun z =>
        (fun x => (x,(rows z).map fun m => X.frame.enc ∘ m)) <$>
          (Prod.fst <$> Report.late X A q₂ (terminal z)))}[Report.event X key w.2 w.1] := by
  let f := fun z : (I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ =>
    (z.1.1,z.1.2.2.2,z.1.2.1.map fun m => X.frame.enc ∘ m)
  have E : f <$> outputs X A
      ((fun z => (key,seen z,(terminal z).1,(terminal z).2,rows z)) <$> path) q₂ =
      (fun w => (key,w)) <$> (path >>= fun z =>
        (fun x => (x,(rows z).map fun m => X.frame.enc ∘ m)) <$>
          (Prod.fst <$> Report.late X A q₂ (terminal z))) := by
    simp only [outputs,Report.late,f,map_bind,bind_map_left,Functor.map_map]
  have H := congrArg (fun r => Pr{let w ← r}[Report.event X w.1 w.2.2 w.2.1]) E
  simp only [prEvent_map] at H
  exact H

end Socket.Credential.MultiUser
