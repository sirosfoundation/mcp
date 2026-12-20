-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiSeparation
import DeviceBinding.PSMultiDraw

/-! A first disclosure entry identifies an actual earlier enrollment with this slot, the exact message and the exact credential. Equal vectors in two different slots are allowed. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N] {n : ℕ}
    (A : Adv GT N) (q₂ : ℕ)
variable (a : Schedule GT (DatePm.Ordered.ps p) n A.St)
local notation "K" => PS.publicKey p.bp₂
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "W" => world e base p gen
local notation "G" => (fun k => a.game (K k))
local notation "Q" => Multi.start e base p A a
local notation "attack" => (fun pk => issuerClient e base A q₂ P R (published p) (visibleNym p) pk a)

omit [DecidableEq (Address GT)] in
private theorem prior {k : Key} {j : Journal n Record (PS.Signature BlsG1)}
    (H : Proven (MultiUser.Tree.reply J k) j) (i : Fin n) (m : Record) (s : PS.Signature BlsG1)
    (mem : Entry.release i m s ∈ j) :
    ∃ later earlier, j = later ++ Entry.release i m s :: earlier ∧
      Entry.reserve i m (some s) ∈ earlier := by
  induction H with
  | start => simp at mem
  | direct _ _ ih | reserve _ _ ih =>
    obtain ⟨l,r,h,t⟩ := ih (List.mem_cons.mp mem |>.resolve_left (by simp))
    exact ⟨_ :: l,r,congrArg (List.cons _) h,t⟩
  | release H prev ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ⟨[],_,rfl,prev⟩
    · obtain ⟨l,r,h,t⟩ := ih tail
      exact ⟨_ :: l,r,congrArg (List.cons _) h,t⟩

include gen in
theorem released {z} (hz : z ∈ support (original e base p A a))
    (i : Fin n) (m : Record) (s : PS.Signature BlsG1)
    (mem : Entry.release i m s ∈ z.1.2) :
    (∃ later earlier, z.1.2 = later ++ Entry.release i m s :: earlier ∧
      Entry.reserve i m (some s) ∈ earlier) ∧
    PS.verify e (config p).base (K z.2.1) m s := by
  have H := (separate e base p A a gen hz).2.1
  have E := prior e base p H i m s mem
  refine ⟨E,signed e base p _ _ _ (H.draw _ (i := i) ?_)⟩
  obtain ⟨l,r,h,t⟩ := E
  rw [h]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ t)

end DeviceBinding.HonestShows.Multi
