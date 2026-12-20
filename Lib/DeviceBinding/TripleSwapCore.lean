-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapFront

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

abbrev Packet := PSDatePm.Packet 6 2 1 2 BLSScalar
abbrev Decor := PSDatePm.Family.Decorated 2 Packet
abbrev Req := PSDatePm.Config.Request 6 1 BLSScalar
abbrev Holder := PSDate.Holder 6 BLSScalar
abbrev Local (GT : Type) := PS.Transcript BLSScalar BlsG1 GT FieldWord 6 2 1

variable (C : Installed) {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : Holder) (q : PluginNonce) (dg : Points → BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)
noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _
local notation "V" => C.toConfig.vector w
local notation "M" => C.toConfig.fullVector w
local notation "L" => C.publish w q

/-- The non-credential outputs and both plugin words come from the front. -/
def extend (R : Req) (a : Local GT) (z : Atom) : Decor :=
  let o := PSDate.Config.assemble (R.atDigest (dg z.1)) z.1 a z.2.1
  PSDatePm.Config.join o R.nym z.2.2.2 z.2.2.1

def addInfo (R : Req) (a : Local GT) (z : Front) : ProbComp (Option Decor) :=
  pure (z.map (extend dg R a))

noncomputable def restore (R : Req) : Front → ProbComp (Option Decor)
  | none => pure none
  | some z => do
    let a ← PS.simulator e C.base C.pg
      (C.toConfig.statement (R.atDigest (dg z.1)) z.1) ($ᵗ FieldWord) scalarAnswer base
    addInfo dg R a (some z)

noncomputable def given (r : Coins) : ProbComp Front := do
  let d ← dayReal C cyclic M q r
  lastReal C M r d

local notation "X" => fun r => C.toConfig.statement (PSDatePm.Config.Request.atDigest L (dg (V r))) (V r)

noncomputable def credential (r : Coins) : ProbComp (Local GT) :=
  PS.real e C.base C.pg ((X) r) ($ᵗ FieldWord) scalarAnswer w.signature M r

theorem disassemble :
    C.boundFresh w q dg cyclic =ᵈ (do
      let r ← $ᵗ Coins
      let a ← credential C e w q dg r
      let z ← given C w q cyclic r
      addInfo dg L a z) := by
  unfold credential given dayReal lastReal PS.real PSDate.Privacy.date
  simp only [PSDatePm.Config.boundFresh,PSDatePm.Config.tapes,PSDatePm.Config.freshAt,
    PSDate.Config.tapes,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun r => ?_
  refine EvalDistEq.bind_right _ fun x => ?_
  refine EvalDistEq.bind_right _ fun t => ?_
  refine EvalDistEq.bind_right _ fun mask => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  refine EvalDistEq.bind_right _ fun board => ?_
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  refine EvalDistEq.bind_right _ fun m => ?_
  refine EvalDistEq.bind_right _ fun c => ?_
  unfold addInfo
  by_cases h : C.keep m = true
  · simp only [h,ite_true,Option.map_some]
    exact EvalDistEq.rfl
  · simp only [h]
    exact EvalDistEq.rfl

theorem coreOnly (ok : C.Valid e w) (gen : Function.Surjective fun a : BLSScalar => a • base) :
    C.boundFresh w q dg cyclic =ᵈ (real C cyclic M q >>= restore C e dg base L) := by
  refine (disassemble C e w q dg cyclic).trans ?_
  change _ =ᵈ ((($ᵗ Coins) >>= given C w q cyclic) >>= _)
  rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun r => ?_
  have auth : PS.Admitted e C.base C.pg ((X) r) w.signature M r :=
    ⟨ok.pair.issued,rfl,rfl⟩
  have law := PS.fresh_query e C.base C.pg ((X) r) ($ᵗ FieldWord) scalarAnswer base gen auth
  refine EvalDistEq.trans (law.bind_left _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) ?_
  apply EvalDistEq.bind_congr_of_support
  intro z hz
  cases z with
  | none =>
    simp only [addInfo,restore,Option.map_none]
    exact EvalDistEq.bind_const _ _
  | some z =>
    simp only [given,lastReal,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨d,_,m,_,c,_,hz⟩ := hz
    split at hz
    · cases hz
      exact EvalDistEq.rfl
    · contradiction

end DeviceBinding.TripleProfile.Swap
