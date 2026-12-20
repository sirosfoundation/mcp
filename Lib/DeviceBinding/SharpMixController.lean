-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixPort

/-! A request supplies the raw vector only for honest enrollment. The controller samples its own nonzero scalar before testing policy, reserves failures, and releases a scalar only with a real credential. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


inductive Request (L N D n : ℕ) (Raw : Type) where
  | issue (m : Honest.Online.Ask L Raw)
  | reserve (i : Fin n) (m : Fin L → Raw)
  | lookup (a : Hash L N D)
  | display (i : Fin n) (q : PluginNonce)
  | corrupt (i : Fin n)
  | skip

inductive Notice (L N D k : ℕ) where
  | issued (s : Option Signature)
  | registered (point : BlsG1) (ok : Bool)
  | value (w : FieldWord)
  | shown (d : Option (Option (Out L N D k) × Option Bool))
  | secret (holder : BLSScalar) (signature : Signature)
  | unavailable
  | skipped

structure Action (L N D k n : ℕ) (Raw S : Type) where
  choose : S → ProbComp (Request L N D n Raw × S)
  hear : S → Notice L N D k → S
structure Schedule (L N D k n : ℕ) (Raw S : Type) where
  actions : List (Action L N D k n Raw S)
  first : S
  cap : Port.Caps
structure Memory (n : ℕ) (S : Type) where
  publicState : S
  privateKeys : Fin n → Option BLSScalarˣ
  index : Option (Fin n)

variable {L N D k n : ℕ} {Raw S : Type} (p : Config L N D)
    (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)]
local notation "P" => channel p pm pol
noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _
noncomputable def prepare (t : Memory n S) :
    Request L N D n Raw → ProbComp ((P).Ask n × Memory n S)
  | .issue m => pure (.issue (0,m),t)
  | .reserve i m =>
    match t.privateKeys i with
    | some u => pure (.reserve i (u.val,u.val • p.bases.holderBase,m),t)
    | none => do
      let u ← $ᵗ BLSScalarˣ
      pure (.reserve i (u.val,u.val • p.bases.holderBase,m),
        {t with privateKeys := Function.update t.privateKeys i (some u), index := some i})
  | .lookup a => pure (.lookup a,t)
  | .display i q => pure (.display i q,t)
  | .corrupt i => pure (.corrupt i,{t with index := some i})
  | .skip => pure (.skip,t)

noncomputable def observe (t : Memory n S) : (P).Answer → Notice L N D k
  | .issued s => .issued s
  | .registered ok =>
      match t.index.bind t.privateKeys with
      | some u => .registered (u.val • p.bases.holderBase) ok
      | none => .unavailable
  | .value w => .value w
  | .shown d => .shown d
  | .secret r =>
      match t.index.bind t.privateKeys with
      | some u => .secret u.val r
      | none => .unavailable
  | .unavailable => .unavailable
  | .skipped => .skipped

noncomputable def convert (a : Action L N D k n Raw S) : (P).Step n (Memory n S) where
  choose t := a.choose t.publicState >>= fun z =>
    prepare p pm pol {t with publicState := z.2,index := none} z.1
  hear t r := {t with publicState := a.hear t.publicState (observe p pm pol t r), index := none}

noncomputable def game (a : Schedule L N D k n Raw S) : Port.Game (P) n (Memory n S) :=
  ⟨a.actions.map (convert p pm pol), ⟨a.first,fun _ => none,none⟩,fun _ => none,a.cap⟩
noncomputable def plan (a : Schedule L N D k n Raw S) :=
  Port.compile (game p pm pol a).steps
    (Port.start (P) n (game p pm pol a).first (fun _ => none) a.cap)

theorem fresh (t : Memory n S) (i : Fin n) (m : Fin L → Raw) (empty : t.privateKeys i = none) :
    prepare p pm pol t (.reserve i m) = (do
      let u ← $ᵗ BLSScalarˣ
      pure (.reserve i (u.val,u.val • p.bases.holderBase,m),
        {t with privateKeys := Function.update t.privateKeys i (some u),index := some i})) := by
  rw [prepare,empty]

theorem onlyWithReply (t : Memory n S) (r : (P).Answer) (h : BLSScalar) (s : Signature)
    (seen : observe p pm pol t r = .secret h s) :
    r = .secret s ∧ ∃ u, t.index.bind t.privateKeys = some u ∧ u.val = h := by
  cases r <;> simp only [observe] at seen <;> try contradiction
  · split at seen <;> contradiction
  · split at seen
    · injection seen with hk he
      exact ⟨by rw [he],_,by assumption,hk⟩
    · contradiction

end DeviceBinding.SharpVec.WithPm.Mixed
