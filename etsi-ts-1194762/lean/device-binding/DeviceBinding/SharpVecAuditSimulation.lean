-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecAuditDisplay
import DeviceBinding.SharpPriorDistance

/-! Retain the complete common view and attach the public audit annotation.
Only a timeout lacks an annotation. Genuine refusals and wallet stops
retain the actual zero run count and a negative return bit. -/

namespace DeviceBinding.SharpVec.Privacy.Audit
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
open Honest Honest.Online.Common
open Socket.Credential.Session
open SharpDate.Privacy.Supplied (timeoutFee)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

abbrev Output (L N D : ℕ) (Raw : Type) := Capped.Shown L N D Raw × Option (ℕ × Bool)

variable {L N D : ℕ} {Raw : Type}

def record (z : AuditView L N D Raw) : Output L N D Raw :=
  (Capped.embed z.1,some (z.2.2,(z.2.1.bind Prod.snd).isSome))

def append (hash : Digest L N D) (y : Capped.Shown L N D Raw) : ProbComp (Output L N D Raw) :=
  match y.2 with
  | none => pure (y,some (0,false))
  | some (_,none) => pure (y,none)
  | some (n,some u) =>
    (fun b => (y,some b)) <$> fromResult y.1.params n hash y.1.initial u.1.2

theorem append_timeout (hash : Digest L N D) (e : Evidence L N D Raw) (n : PluginNonce) :
    append hash (e,some (n,none)) = pure ((e,some (n,none)),none) := rfl

theorem append_refusal (hash : Digest L N D) (e : Evidence L N D Raw) :
    append hash (e,none) = pure ((e,none),some (0,false)) := rfl

theorem append_guard (hash : Digest L N D) (e : Evidence L N D Raw) (n : PluginNonce)
    (u : Privacy.Full L N D) (stop : u.1.2.1 = none) :
    append hash (e,some (n,some u)) = pure ((e,some (n,some u)),some (0,false)) := by
  simp only [append,fromResult,retain,stop,Option.map_none,map_pure]

theorem append_fst (hash : Digest L N D) (y : Capped.Shown L N D Raw) :
    Prod.fst <$> append hash y =ᵈ (pure y : ProbComp (Capped.Shown L N D Raw)) := by
  rcases y with ⟨e,(_|⟨n,(_|u)⟩)⟩
  · rw [append_refusal,map_pure]
  · rw [append_timeout,map_pure]
  · simp only [append,Functor.map_map]
    exact EvalDistEq.map_const (fromResult e.params n hash e.initial u.1.2) _

theorem append_support (hash : Digest L N D) (y : Capped.Shown L N D Raw)
    {z} (hz : z ∈ support (append hash y)) :
    z.1 = y ∧ (z.2 = none ↔ ∃ n, y.2 = some (n,none)) := by
  rcases y with ⟨e,(_|⟨n,(_|u)⟩)⟩
  · rw [append_refusal,support_pure,Set.mem_singleton_iff] at hz
    simp [hz]
  · rw [append_timeout,support_pure,Set.mem_singleton_iff] at hz
    simp [hz]
  · simp only [append,support_map] at hz
    obtain ⟨b,_,rfl⟩ := hz
    simp

private def pack (v : View L N D Raw × ℕ × Bool) : Output L N D Raw :=
  (Capped.embed v.1,some v.2)

private theorem pack_display :
    (fun z => pack (display z)) = (record : AuditView L N D Raw → Output L N D Raw) := by
  rfl

private theorem pack_public (hash : Digest L N D) (z : View L N D Raw) :
    pack <$> publicDisplay hash z = append hash (Capped.embed z) := by
  rw [publicDisplay,Functor.map_map]
  rcases z with ⟨e,(_|⟨n,u⟩)⟩
  · simp only [Option.map,publicCountBit,map_pure]
    rfl
  · rfl

theorem from_display (hash : Digest L N D) (a : ProbComp (AuditView L N D Raw))
    (o : ProbComp (View L N D Raw)) (law : display <$> a =ᵈ (o >>= publicDisplay hash)) :
    record <$> a =ᵈ ((Capped.embed <$> o) >>= append hash) := by
  have eq := law.map pack
  rw [Functor.map_map,pack_display,map_bind] at eq
  simp only [pack_public] at eq
  rw [bind_map_left]
  exact eq

variable [DecidableEq (Address L N D)]

variable (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D) (side : Bool)
    (setup : Setup p x) (left : Cleared p policy i) (right : Cleared p policy j)
include setup left right

theorem fill_law :
    record <$> auditReal p hash cyclic x policy i j nonce initial side =ᵈ
      ((Capped.embed <$> real p hash cyclic x policy i j nonce initial side) >>= append hash) :=
  from_display hash _ _
    (display_law p hash cyclic x policy i j nonce initial side setup left right)

theorem capped_distance (Y : ProbComp (Capped.Shown L N D Raw)) :
    tv (record <$> auditReal p hash cyclic x policy i j nonce initial side)
      (Y >>= append hash) =
    tv (Capped.embed <$> real p hash cyclic x policy i j nonce initial side) Y :=
  SharpDate.Honest.Online.Common.Prior.augment_law (append hash) Prod.fst
    (append_fst hash) (fill_law p hash cyclic x policy i j nonce initial side setup left right) Y

theorem capped_bound (book : Finset FieldWord) (t : ℕ)
    (matched : Matched p policy i j) (cover : Privacy.Covers initial book) :
    tv (record <$> auditReal p hash cyclic x policy i j nonce initial side)
      (Capped.issued p hash cyclic x policy i j nonce initial book t >>= append hash)
      ≤ timeoutFee book.card t :=
  (capped_distance p hash cyclic x policy i j nonce initial side setup left right _).trans_le
    (Capped.fixed_bound p hash cyclic x policy i j nonce initial book t
      side setup left right matched cover)

theorem simulated_empty (matched : Matched p policy i j) :
    display <$> auditReal p hash cyclic x policy i j nonce (fun _ => none) side =ᵈ
      (simulatedAt p hash cyclic x policy i j nonce >>= publicDisplay hash) :=
  (display_law p hash cyclic x policy i j nonce _ side setup left right).trans
    ((simulatedAt_law p hash cyclic x policy i j nonce setup left right matched side).bind_left _)

end DeviceBinding.SharpVec.Privacy.Audit
