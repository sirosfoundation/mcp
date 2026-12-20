-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFresh
import DeviceBinding.SharpHonestWallet

/-! Reconstruction of the entire lazy table. The holder, validity and
DATE addresses are calculated from the packet alone. The table still
contains every original row, with the three new cells added on success.
The honest process rejects before its first read on an identity point. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

def keys (o : Packet) : Fin 3 → Address :=
  let f := front p d n hash o.points
  ![.holder f (holderFirst f.statement o.holder),
    .validity f (firstMessage f.statement o.validity),
    .date (readKey d p.pg f.dateView o.date)]

def enabled (v : Points) : Bool := decide (v.blinded ≠ 0 ∧ v.commitment ≠ 0)

variable (r : Honest.Draw d)

local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "A" => Honest.answer p d n hash cyclic w r
local notation "K" => Honest.keep p w r.t r.rho

theorem keys_answer (a b c : FieldWord) :
    keys p d n hash (A a b c) = Q := by
  let s := prepare p w r.t n r.rho
  funext i
  fin_cases i
  · exact congrArg (Address.holder _)
      (honest_holder_first s (w.holder + r.t.shift) r.t.holderMask (scalarAnswer a) rfl)
  · exact congrArg (Address.validity _)
      (honest_first s _ r.t.mask (scalarAnswer b) (represents_honest p w r.t n r.rho))
  · exact congrArg Address.date (date_readback d p.pg
      (front p d n hash (walletPoints p n w r.t r.rho)).dateView
      cyclic (w.value,r.rho) r.tape c)

variable [DecidableEq Address] (start : Honest.Table)

/-- Replay the three updates in wallet order using only public data. -/
def install (z : Extended) : Honest.Result :=
  let q := keys p d n hash z.packet
  (some z.packet,
    Function.update (Function.update (Function.update start
      (q 0) (some z.holderWord)) (q 1) (some z.validityWord)) (q 2) (some z.dateWord))

def Clear : Prop :=
  ∀ r : Honest.Draw d, Honest.keep p w r.t r.rho = true →
    ∀ i, start (Honest.queries p d n hash cyclic w r i) = none

omit [DecidableEq Address] in
theorem empty_clear : Clear p d n hash cyclic w (fun _ => none) := fun _ _ _ => rfl

theorem read_install (freshRows : ∀ i, start (Q i) = none) (pass : K = true) :
    Honest.readPacket p d n hash cyclic w start r = (do
      let a ← $ᵗ FieldWord
      let b ← $ᵗ FieldWord
      let c ← $ᵗ FieldWord
      pure (install p d n hash start ⟨A a b c,a,b,c⟩)) := by
  obtain ⟨ba,ca,cb⟩ := Honest.distinct_queries p d n hash cyclic w r
  simp only [Honest.readPacket,pass,ite_true]
  rw [PSDate.Config.fresh_step _ _ (freshRows 0)]
  simp only [bind_assoc,pure_bind]
  congr 1
  funext a
  rw [PSDate.Config.fresh_step _ _ ((Function.update_of_ne ba _ _).trans (freshRows 1))]
  simp only [bind_assoc,pure_bind]
  congr 1
  funext b
  rw [PSDate.Config.fresh_step _ _ ((Function.update_of_ne cb _ _).trans
    ((Function.update_of_ne ca _ _).trans (freshRows 2)))]
  simp only [bind_assoc,pure_bind,install,keys_answer]

/-- Abort is tested on this same point sample, before programming any
logical addresses. -/
def release (v : Points) : ProbComp Honest.Result :=
  if enabled v then install p d n hash start <$> atPoints p d n hash cyclic v
  else pure (none,start)

def afterDraws (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) : ProbComp Honest.Result := do
  let mask ← $ᵗ Mask
  let holderMask ← $ᵗ BLSScalar
  let board ← $ᵗ Tape d
  Honest.readPacket p d n hash cyclic w start
    ⟨⟨r₁,r₂,shift,mask,holderMask⟩,rho,board⟩

theorem release_law (clear : Clear p d n hash cyclic w start)
    (lower : d.lo ≤ w.value.val) (upper : w.value.val ≤ d.hi)
    (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) :
    afterDraws p d n hash cyclic w start rho shift r₁ r₂ =ᵈ
      release p d n hash cyclic start (walletPoints p n w (blank shift r₁ r₂) rho) := by
  unfold release afterDraws
  split
  next pass =>
    refine EvalDistEq.trans ?_ ((fresh_law p d n hash cyclic w rho
      (blank shift r₁ r₂) lower upper).map (install p d n hash start))
    simp only [fresh,map_bind,map_pure]
    refine EvalDistEq.bind_right _ fun mask => ?_
    refine EvalDistEq.bind_right _ fun h => ?_
    refine EvalDistEq.bind_right _ fun t => ?_
    let u : Honest.Draw d := ⟨⟨r₁,r₂,shift,mask,h⟩,rho,t⟩
    rw [read_install p d n hash cyclic w u start (clear u pass) pass]
    exact EvalDistEq.rfl
  next fail =>
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Mask) _)
    refine EvalDistEq.bind_right _ fun mask => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ BLSScalar) _)
    refine EvalDistEq.bind_right _ fun h => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Tape d) _)
    refine EvalDistEq.bind_right _ fun t => ?_
    unfold Honest.readPacket
    split
    · rename_i hpass
      exact (fail hpass).elim
    · exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Privacy
