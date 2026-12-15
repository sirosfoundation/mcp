-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDrawSigner

/-! # Repeated successful requests and a forwarded refusal

The successful-log convention is newest first. The same vector may enter
twice. The middle refusal consumes the second ticket, so the duplicate
and final distinct request use draws three and four respectively. -/

namespace DeviceBinding.BbsDraw
open Star Socket Socket.Credential AnonymousEnrollment OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G H Chal Out : Type} {L P : ℕ} [AddCommGroup G] [Module BLSScalar G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer BLSScalar G L}
  (X : PairSocket BLSScalar G L P S I)

local notation "R" => signer X

variable (k : I.K)
local notation "Messages" => Fin L → BLSScalar
local notation "Send" => unifSpec + Issuance.Send BLSScalar G BLSScalar L

def send (m : Fin L → BLSScalar) : OracleComp (Send) (Option (G × BLSScalar)) :=
  liftM ((Send).query (.inr m))

def transcript (m u : Fin L → BLSScalar) : OracleComp (Send) (List (Option (G × BLSScalar))) := do
  let a ← send m
  let b ← send u
  let c ← send m
  let d ← send u
  pure [a,b,c,d]

theorem duplicate_refusal (m u : Fin L → BLSScalar)
    (x y z : BLSScalar) (sx sy sz : G × BLSScalar)
    (a : (R).returns k x m = some sx)
    (b : (R).returns k y m = some sy)
    (c : (R).returns k z u = some sz)
    (more : List BLSScalar) :
    (simulateQ (((R).install (4+more.length)).signImpl k) (transcript m u)).run
      (x :: 0 :: y :: z :: more,[]) =
      pure ([some sx,none,some sy,some sz],more,[u,m,m]) := by
  simp only [transcript,send,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,simulateQ_pure,StateT.run_pure]
  simp only [Machine.signImpl,StateT.run,pure_bind]
  change pure ([(R).returns k x m,(R).returns k 0 u,(R).returns k y m,(R).returns k z u],more,
    Machine.record u ((R).returns k z u) (Machine.record m ((R).returns k y m)
      (Machine.record u ((R).returns k 0 u) (Machine.record m ((R).returns k x m) [])))) = _
  rw [refuses,a,b,c]
  rfl

theorem draw_support (t : List BLSScalar) : t ∈ support ((R).tape k t.length) := by
  induction t with
  | nil => simp [FreshSigner.tape]
  | cons d t ih =>
    change _ ∈ support ((R).tape k (t.length+1))
    change d :: t ∈ support ((R).draw k >>= fun x => (R).tape k t.length >>= fun xs => pure (x :: xs))
    rw [mem_support_bind_iff]
    refine ⟨d,supports d,?_⟩
    rw [mem_support_bind_iff]
    exact ⟨t,ih,by simp⟩

theorem duplicate_reachable (m u : Fin L → BLSScalar)
    (x y z : BLSScalar) (sx sy sz : G × BLSScalar)
    (a : (R).returns k x m = some sx)
    (b : (R).returns k y m = some sy)
    (c : (R).returns k z u = some sz) (different : x ≠ y) :
    sx ≠ sy ∧ ([some sx,none,some sy,some sz],[u,m,m]) ∈ support (do
      let tape ← ((R).install 4).initial k
      let result ← (simulateQ (((R).install 4).signImpl k) (transcript m u)).run (tape,[])
      pure (result.1,result.2.2)) := by
  constructor
  · intro h
    exact different ((sound X k m x sx a).1.trans ((congrArg Prod.snd h).trans (sound X k m y sy b).1.symm))
  · rw [mem_support_bind_iff]
    refine ⟨[x,0,y,z],draw_support X k [x,0,y,z],?_⟩
    have eq := duplicate_refusal X k m u x y z sx sy sz a b c []
    rw [show 4 + ([] : List BLSScalar).length = 4 from rfl] at eq
    rw [eq,pure_bind]
    simp

end DeviceBinding.BbsDraw
