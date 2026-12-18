-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecReads

/-! The public simulation at a fixed public preparation. The three
oracle words are sampled before simulating the responses. Wallet
stops reveal the same preparation and leave the table unchanged. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L)

def enabled (v : Points BlsG1 N) : Bool :=
  decide (v.blinded ≠ 0 ∧ ∀ j, v.commitments j ≠ 0)

def atPoints (seen : Fin D → BLSScalar) (v : Points BlsG1 N) : ProbComp (Extended L N D) := do
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let c ← $ᵗ FieldWord
  localSim p n hash cyclic seen v a b c

variable (rho : Fin N → BLSScalar) (shift : BLSScalar) (r₁ r₂ : BLSScalarˣ)

def masks : ProbComp (Honest.Draw p) := do
  let mask ← $ᵗ (Secrets BLSScalar L N)
  let h ← $ᵗ BLSScalar
  let board ← $ᵗ SharpDate.Tape p.date
  pure ⟨⟨r₁,r₂,shift,mask,h⟩,rho,board⟩

local notation "M" => masks p rho shift r₁ r₂
local notation "V" => Honest.walletPoints p.bases p.layout w (blank shift r₁ r₂) rho

def fresh : ProbComp (Extended L N D) := do
  let r ← M
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let c ← $ᵗ FieldWord
  pure ⟨Honest.answer p n hash cyclic w r a b c,a,b,c⟩

theorem fresh_law (lo : p.date.lo ≤ (Honest.selected p w.value).val)
    (hi : (Honest.selected p w.value).val ≤ p.date.hi) :
    fresh p n hash cyclic w rho shift r₁ r₂ =ᵈ atPoints p n hash cyclic (revealed p w) V := by
  let words := do
    let a ← $ᵗ FieldWord
    let b ← $ᵗ FieldWord
    let c ← $ᵗ FieldWord
    pure (a,b,c)
  let f (r : Honest.Draw p) (u : FieldWord × FieldWord × FieldWord) : Extended L N D :=
    ⟨Honest.answer p n hash cyclic w r u.1 u.2.1 u.2.2,u.1,u.2.1,u.2.2⟩
  have swap := EvalDistEq.bind_bind_swap M words (fun r t => pure (f r t))
  simp only [words,bind_assoc,pure_bind] at swap
  refine swap.trans ?_
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b =>
    EvalDistEq.bind_right _ fun c => ?_
  simp only [masks,bind_assoc,pure_bind]
  exact local_law p n hash cyclic w rho (blank shift r₁ r₂) lo hi a b c

variable [DecidableEq (Address L N D)] (start : Honest.Table L N D)

def Clear : Prop :=
  ∀ r : Honest.Draw p, Honest.keep p w r.t r.rho = true →
    ∀ i, start (Honest.queries p n hash cyclic w r i) = none

def release (seen : Fin D → BLSScalar) (v : Points BlsG1 N) : ProbComp (Honest.Result L N D) :=
  if enabled v then install p n hash start <$> atPoints p n hash cyclic seen v
  else pure (none,start)

theorem release_law (clear : Clear p n hash cyclic w start)
    (lo : p.date.lo ≤ (Honest.selected p w.value).val)
    (hi : (Honest.selected p w.value).val ≤ p.date.hi) :
    (M >>= Honest.readPacket p n hash cyclic w start) =ᵈ
      release p n hash cyclic start (revealed p w) V := by
  unfold release
  split
  next pass =>
    refine EvalDistEq.trans ?_
      ((fresh_law p n hash cyclic w rho shift r₁ r₂ lo hi).map (install p n hash start))
    simp only [fresh,masks,map_bind,map_pure,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun mask => EvalDistEq.bind_right _ fun h =>
      EvalDistEq.bind_right _ fun t => ?_
    let u : Honest.Draw p := ⟨⟨r₁,r₂,shift,mask,h⟩,rho,t⟩
    rw [read_install p n hash cyclic w u start (clear u pass) pass]
  next fail =>
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const M _)
    simp only [masks,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun mask => EvalDistEq.bind_right _ fun h =>
      EvalDistEq.bind_right _ fun t => ?_
    unfold Honest.readPacket
    split
    · rename_i hpass
      exact (fail hpass).elim
    · exact EvalDistEq.rfl

end DeviceBinding.SharpVec.Privacy
