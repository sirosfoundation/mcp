-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueTape
import Socket.Credential.TypedIssueForger

/-! # One public committed-disclosure marginal

The predicate readers may inspect the entire simulated tape. Projecting
their joint output to the committed-disclosure return still yields the
original game with the public reader alone. This is what lets the signer
reduction run without the issuer secret or private tape. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)

variable (i : Issuer d) (p : Wallet d i) (e : CoreReader d i p) (t : Tape d i p)
local notation "m" => d.point.whole
local notation "wp" => (wallet d i p t)
local notation "SideView" => (Base d i p t)

abbrev PointWith := SideView × Option (Cred d)
abbrev Local := Projected m wp 0
abbrev Joint := Actual m wp

def attach (v : PointWith d i p t) : Sample d i p :=
  (reconstruct d i p t v.1,v.2)

def unpack (v : PointWith d i p t) : Local d i p t :=
  ⟨v.1,v.2.map ((d.point.adapter 0).decode (Selected.sent wp v.1).index)⟩

def observe (z : Local d i p t) : Sample d i p :=
  (reconstruct d i p t z.1,z.2.map fun w => (w.2.1,w.2.2,fun j => (w.1 j).2))

def generate : ProbComp (PointWith d i p t) := do
  let v ← initial d i p t
  Prod.mk v <$> invoke d i p e (reconstruct d i p t v)

theorem simulated_trial : attach d i p t <$> generate d i p e t =ᵈ trial d i p e := by
  refine EvalDistEq.trans ?_ ((law d i p t).bind_left
    (fun z => Prod.mk z <$> invoke d i p e z))
  simp only [generate,map_bind,bind_map_left,Functor.map_map]
  rfl

theorem simulated_local :
    unpack d i p t <$> generate d i p e t =
      localRun m d.c wp 0 (cdRead d i p e t) := by
  simp only [generate,localRun,initial,cdRead,map_bind,Functor.map_map]
  refine bind_congr fun z => ?_
  erw [Functor.map_map]
  rfl

theorem observed (v : PointWith d i p t) :
    observe d i p t (unpack d i p t v) = attach d i p t v := by
  rcases v with ⟨v,_|w⟩ <;> rfl

theorem cd_missed (v : PointWith d i p t)
    (h : missed m d.c wp 0 (unpack d i p t v)) : cdMiss d i p (attach d i p t v) := by
  refine ⟨h.1,?_⟩
  rintro ⟨w,returned,ok⟩
  have eq : v.2 = some w := returned
  let a := d.point.adapter 0
  let o := Selected.sent wp v.1
  exact h.2 ⟨a.decode o.index w,congrArg (Option.map (a.decode o.index)) eq,
    a.sound v.1.1 o.index o.issuer o.commitments w ok⟩

theorem cd_le :
    Pr{let z ← localRun m d.c wp 0 (cdRead d i p e t)}[missed m d.c wp 0 z] ≤
      cdLoss d i p e := by
  erw [← simulated_local d i p e t,prEvent_map,cdLoss,
    ← (simulated_trial d i p e t).prEvent_eq,prEvent_map]
  exact prEvent_mono _ _ _ (cd_missed d i p t)

abbrev Remaining := ∀ j : Fin d.P, ReadAt m wp j.succ

def readers (r : Remaining d i p t) : Side.Family m wp :=
  Fin.cases (motive := fun j => ReadAt m wp j) (cdRead d i p e t) r

variable (r : Remaining d i p t)

def visible (z : Joint d i p t) := observe d i p t (project m wp 0 z)

theorem retained :
    visible d i p t <$> actual m d.c wp (readers d i p e t r) =ᵈ trial d i p e := by
  have H := (projection m d.c wp (readers d i p e t r) 0).map (observe d i p t)
  rw [Functor.map_map] at H
  refine H.trans ?_
  change observe d i p t <$> localRun m d.c wp 0 (cdRead d i p e t) =ᵈ _
  erw [← simulated_local d i p e t,Functor.map_map]
  have eq : (fun a => observe d i p t (unpack d i p t a)) = attach d i p t :=
    funext (observed d i p t)
  rw [eq]
  exact simulated_trial d i p e t

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
