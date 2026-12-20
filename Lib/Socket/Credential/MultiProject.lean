-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServicePrefix

/-! Project any real two-stage prefix to the authentication report, carrying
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
  (q₂ : ℕ) (keys : ProbComp I.Key) (path : I.Key → ProbComp Z)
  (seen : Z → B) (terminal : Z → A.St × Cache H Chal) (rows : Z → List (Fin L → Msg))
open Pair.Service

theorem project :
    (fun z => (z.1.1,X.authOut z.1.2.2.2,z.1.2.1)) <$>
      outputs X A (keys >>= fun k =>
        (fun z => (k,seen z,(terminal z).1,(terminal z).2,rows z)) <$> path k) q₂ =
    (keys >>= fun k =>
      (fun x => (k,x.1,x.2)) <$> (path k >>= fun z =>
      (fun x => (x,rows z)) <$> (Prod.fst <$> late X A q₂ (terminal z)))) := by
  simp only [outputs,late,map_bind,bind_assoc,bind_map_left,Functor.map_map]

end Socket.Credential.MultiUser
