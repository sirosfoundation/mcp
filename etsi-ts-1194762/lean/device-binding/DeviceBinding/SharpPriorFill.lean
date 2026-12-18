-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorTwoRequests
import DeviceBinding.SharpHonestCommonTimeout

/-! Retain the complete common view and attach the public audit annotation.
Only a timeout lacks an annotation. Genuine refusals and wallet stops
retain the actual zero run count and a negative return bit. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs)
open Privacy.SameDateShow (returned display IssuerView unpack audit_unpack)
open Privacy.SameDateShow.Prior (fromResult publicCountBit publicDisplay)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

abbrev Output (Raw : Type) := Capped.Shown Raw × Option (ℕ × Bool)

variable {Raw : Type}

def record (z : AuditView Raw) : Output Raw :=
  (Capped.embed z.1,some (z.2.2,returned z.2.1))

def append (hash : Digest) (y : Capped.Shown Raw) : ProbComp (Output Raw) :=
  match y.2 with
  | none => pure (y,some (0,false))
  | some (_,none) => pure (y,none)
  | some (n,some u) =>
    (fun b => (y,some b)) <$> fromResult y.1.params y.1.request n hash y.1.initial u.1.2

theorem append_timeout (hash : Digest) (e : Evidence Raw) (n : PluginNonce) :
    append hash (e,some (n,none)) = pure ((e,some (n,none)),none) := rfl

theorem append_refusal (hash : Digest) (e : Evidence Raw) :
    append hash (e,none) = pure ((e,none),some (0,false)) := rfl

theorem append_guard (hash : Digest) (e : Evidence Raw) (n : PluginNonce)
    (u : Privacy.Full) (stop : u.1.2.1 = none) :
    append hash (e,some (n,some u)) = pure ((e,some (n,some u)),some (0,false)) := by
  simp only [append,fromResult,retain,stop,Option.map_none,map_pure]

theorem append_fst (hash : Digest) (y : Capped.Shown Raw) :
    Prod.fst <$> append hash y =ᵈ (pure y : ProbComp (Capped.Shown Raw)) := by
  rcases y with ⟨e,(_|⟨n,(_|u)⟩)⟩
  · rw [append_refusal,map_pure]
  · rw [append_timeout,map_pure]
  · simp only [append,Functor.map_map]
    exact EvalDistEq.map_const (fromResult e.params e.request n hash e.initial u.1.2) _

theorem append_support (hash : Digest) (y : Capped.Shown Raw)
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

private def pack (v : IssuerView Raw × ℕ × Bool) : Output Raw :=
  (Capped.embed (unpack v.1),some v.2)

private theorem pack_display :
    (fun z => pack (display z)) = (record : AuditView Raw → Output Raw) := by
  funext z
  simp only [pack,display,audit_unpack,record]

private theorem pack_public (hash : Digest) (z : View Raw) :
    pack <$> publicDisplay hash z = append hash (Capped.embed z) := by
  rw [publicDisplay,Functor.map_map]
  rcases z with ⟨e,(_|⟨n,u⟩)⟩
  · simp only [Option.map,publicCountBit,map_pure]
    rfl
  · rfl

private theorem from_display (hash : Digest) (a : ProbComp (AuditView Raw))
    (o : ProbComp (View Raw)) (law : display <$> a =ᵈ (o >>= publicDisplay hash)) :
    record <$> a =ᵈ ((Capped.embed <$> o) >>= append hash) := by
  have eq := law.map pack
  rw [Functor.map_map,pack_display,map_bind] at eq
  simp only [pack_public] at eq
  rw [bind_map_left]
  exact eq

variable [DecidableEq Address]

theorem fill_law (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table) (side : Bool)
    (setup : Setup p x) (left : Cleared p d policy i) (right : Cleared p d policy j) :
    record <$> auditReal p d hash cyclic x policy i j nonce initial side =ᵈ
      ((Capped.embed <$> real p d hash cyclic x policy i j nonce initial side) >>= append hash) :=
  from_display hash _ _ (Privacy.SameDateShow.Prior.display_law p d hash cyclic x policy
    i j nonce initial side setup left right)

theorem sample_fill (s : Scope) (R : Registration Raw) (i j : Inputs Raw)
    (ok : Eligibility.AdmittedWhenSignable R i j s) (side : Bool) :
    record <$> sampleAudit s R i j side =ᵈ
      ((Capped.embed <$> sampled s R i j side) >>= append s.hash) :=
  from_display s.hash _ _ (display_law s R i j ok side)

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
