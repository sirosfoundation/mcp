-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyHits

/-! Compare a real prior cache with a fresh execution whose cells are
added only in unused positions. The sole disagreement to be censored
is a release which reads at least one existing cell. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
    (start : Honest.Table)

def preparation (r : Honest.Draw d) : Front :=
  front p d n hash (walletPoints p n w r.t r.rho)

def merge (new : Honest.Table) : Honest.Table :=
  fun i => match start i with
    | none => new i
    | some a => some a

def restore (z : Observation) : Observation :=
  (z.1,z.2.1,merge start z.2.2)

theorem merge_empty : merge start (fun _ => none) = start := by
  funext i
  unfold merge
  cases start i <;> rfl

/-- A real abort has a disabled preparation. The additional case of
an enabled preparation with no packet is reserved for the public
simulator's suppression of a collision. -/
def collision (z : Observation) : Prop :=
  enabled z.1.points = true ∧
    match z.2.1 with
    | none => True
    | some o => Occupied start (keys p d n hash o)

instance decOccupied (q : Fin 3 → Address) : Decidable (Occupied start q) := by
  unfold Occupied
  infer_instance

instance decCollision (z : Observation) : Decidable (collision p d n hash start z) := by
  unfold collision
  cases z.2.1 <;> simp only <;> infer_instance

theorem collision_restore (z : Observation) :
    collision p d n hash start (restore start z) ↔ collision p d n hash start z := Iff.rfl

local notation "Q" => Honest.queries p d n hash cyclic w
local notation "P" => preparation p d n hash w
local notation "Bad" => collision p d n hash start
local notation "Read" => Honest.readPacket p d n hash cyclic w

variable [DecidableEq Address]

theorem merge_update (j : Address) (miss : start j = none)
    (a : FieldWord) (t : Honest.Table) :
    merge start (Function.update t j (some a)) =
      Function.update (merge start t) j (some a) := by
  funext i
  by_cases e : i = j
  · subst i
    simp only [merge,miss,Function.update_self]
  · rw [Function.update_of_ne e]
    unfold merge
    rw [Function.update_of_ne e]

theorem same_read (r : Honest.Draw d)
    (safe : ¬Hit p d n hash cyclic w start r) :
    (fun z => (P r,z)) <$> Read start r =
      (fun z => restore start (P r,z)) <$> Read (fun _ => none) r := by
  by_cases pass : Honest.keep p w r.t r.rho = true
  · have clear (i : Fin 3) : start (Q r i) = none := by
      cases h : start (Q r i) with
      | none => rfl
      | some a => exact (safe ⟨pass,i,by rw [h]; rfl⟩).elim
    rw [read_install p d n hash cyclic w r start clear pass,
      read_install p d n hash cyclic w r (fun _ => none) (fun _ => rfl) pass]
    simp only [map_bind,map_pure,restore,install,keys_answer,
      merge_update start _ (clear 2),merge_update start _ (clear 1),
      merge_update start _ (clear 0),merge_empty]
  · simp only [Honest.readPacket,ite_eq_right pass,map_pure,restore,merge_empty]

theorem collision_on_read (r : Honest.Draw d) (fromTable : Honest.Table)
    {z : Honest.Result} (h : z ∈ support (Read fromTable r)) :
    Bad (P r,z) ↔ Hit p d n hash cyclic w start r := by
  have E := (Honest.read_support p d n hash cyclic w r fromTable h).2.2
  split at E
  next pass =>
    obtain ⟨_,out⟩ := E
    have e := out _ (Honest.total_extends z.2)
    simp only [collision,e,keys_agree,Honest.replay]
    exact Iff.rfl
  next fail =>
    have off : ¬enabled (P r).points = true := fail
    exact ⟨fun h => (off h.1).elim,fun h => (fail h.1).elim⟩

omit [DecidableEq Address] in
private theorem fixed {A B : Type} (src : ProbComp A) (f : A → B) (b : B)
    (h : ∀ a ∈ support src, f a = b) :
    f <$> src =ᵈ (pure b : ProbComp B) := by
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.map_const src b)
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  have E := bind_congr_of_forall_mem_support src
    (f := pure ∘ f) (g := fun _ => pure b) (fun x hx => congrArg pure (h x hx))
  rw [E]
  exact EvalDistEq.rfl

theorem censored :
    censor Bad <$> withFront p d n hash cyclic w start =ᵈ
      (censor Bad ∘ restore start) <$> withFront p d n hash cyclic w (fun _ => none) := by
  unfold withFront
  rw [map_bind,map_bind]
  refine EvalDistEq.bind_right _ fun r => ?_
  rw [← map_eq_pure_bind,← map_eq_pure_bind,Functor.map_map,Functor.map_map]
  by_cases hit : Hit p d n hash cyclic w start r
  · refine (fixed _ _ none ?_).trans (fixed _ _ none ?_).symm
    · intro z hz
      exact ite_eq_left ((collision_on_read p d n hash cyclic w start r start hz).mpr hit)
    · intro z hz
      exact ite_eq_left ((collision_on_read p d n hash cyclic w start r _ hz).mpr hit)
  · have E := congrArg (fun q : ProbComp Observation => censor Bad <$> q)
      (same_read p d n hash cyclic w start r hit)
    rw [Functor.map_map,Functor.map_map] at E
    unfold preparation at E
    rw [E]
    exact EvalDistEq.rfl

theorem hit_probability :
    Pr{let z ← withFront p d n hash cyclic w start}[Bad z] =
      Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  have E : Bad <$> withFront p d n hash cyclic w start =ᵈ
      Hit p d n hash cyclic w start <$> Honest.draws d := by
    rw [withFront,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun r => ?_
    rw [← map_eq_pure_bind,Functor.map_map]
    exact fixed _ _ _ (fun z hz =>
      propext (collision_on_read p d n hash cyclic w start r start hz))
  simpa only [prEvent_map,id] using E.prEvent_eq id

end DeviceBinding.SharpDate.Privacy
