-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedFamily
import Socket.Credential.IssuancePrefix

/-! # Signing access for committed disclosure

The issuer signs the message vector directly. The successful log stays
inside the challenger and contains the successful vectors in order of
recording, including duplicates. A refusal may consume private state.
Issuance ends before the verifier samples its nonce. The wallet receives
the public key and public setup, then chooses a typed statement and packet.
No issuance oracle is used to prepare a post-nonce reply. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)

abbrev Params := d.U × Parameters (Slots d.S₀ d.S)
abbrev Stmt := Statement d.F d.Context d.L d.N d.width d.Public
abbrev Output := (Fin d.N → d.G) × Parameters (Slots d.Y₀ d.Y)
abbrev Values := Fin d.L → d.F
abbrev Cred := AuthWitness d.F d.A d.R d.L d.N

structure Issuer where
  Key : Type
  Tape : Type
  keygen : ProbComp Key
  publicKey : Key → d.PK
  initial : Key → ProbComp Tape
  sign : Key → Tape → Values d → Option d.A × Tape
  allows : d.PK → Values d → Bool
  Nonce : Type
  nonce : ProbComp Nonce
  readNonce : d.Context → Option Nonce

variable (i : Issuer d)

def scheme : Scheme d.F d.L where
  Key := i.Key
  Public := d.PK
  Domain := Unit
  Auth := d.A
  Failure := Empty
  pk := i.publicKey
  domain _ := ()
  verifies k _ := d.verify (i.publicKey k)
  failed _ _ := fun x => nomatch x

def signer : Machine (scheme d i) d.A Unit i.Tape where
  keyGen := i.keygen
  initial := i.initial
  step k _ t v :=
    let y := i.sign k t v
    (y.1.map (fun a => (a,())),y.2)

def policy : Issuance.Policy d.F d.PK d.F d.L := ⟨id,i.allows⟩

structure Wallet where
  T : Type
  before : d.PK → Params d → OracleComp (Issuance.Prefix d.F d.A Unit d.L) T
  after : d.PK → Params d → T → i.Nonce → Stmt d × Output d

variable (p : Wallet d i)

abbrev CoreReader := d.PK → Params d → p.T → i.Nonce → ProbComp (Option (Cred d))

/-- The state and successful log are returned by the issuer experiment.
Only the public state, public setup, key and nonce go to the reader. -/
abbrev Prefix := i.Key × p.T × List (Values d)
abbrev Run := Params d × Prefix d i p × i.Nonce
abbrev Sample := Run d i p × Option (Cred d)

def setup := publicSetup d.c d.core d.plugins

noncomputable def play : ProbComp (Run d i p) := do
  let h ← setup d
  let t ← Issuance.startAt (signer d i) (policy d i) p.before h
  let n ← i.nonce
  pure (h,t,n)

def key (z : Run d i p) := i.publicKey z.2.1.1
def sent (z : Run d i p) := p.after (key d i p z) z.1 z.2.1.2.1 z.2.2

def accepts (z : Run d i p) : Prop :=
  let v := sent d i p z
  i.readNonce v.1.context = some z.2.2 ∧
  verifier d.core d.plugins z.1 v.1 (key d i p z) v.2

def explains (z : Run d i p) (m : Values d) : Prop :=
  let v := sent d i p z
  m ∈ z.2.1.2.2 ∧ i.allows (key d i p z) m = true ∧
    ∃ a aux, claim d.verify d.phi v.1 (key d i p z) m a aux ∧
      ∃ ρ, v.2.1 = d.c.vector z.1.1 (m ∘ v.1.committed) ρ

def unsupported (z : Run d i p) : Prop :=
  accepts d i p z ∧ ¬ ∃ m, explains d i p z m

variable (e : CoreReader d i p)

def invoke (z : Run d i p) := e (key d i p z) z.1 z.2.1.2.1 z.2.2

noncomputable def trial : ProbComp (Sample d i p) := do
  let z ← play d i p
  Prod.mk z <$> invoke d i p e z

def cdMiss (y : Sample d i p) : Prop :=
  let v := sent d i p y.1
  let cd := coreInput v.1 (key d i p y.1) v.2.1
  d.core.check y.1.1.1 (y.1.1.2 0) cd (v.2.2 0) ∧
    ¬ ∃ w, y.2 = some w ∧ credential d.c d.verify y.1.1.1 cd w

noncomputable def cdLoss := Pr{let z ← trial d i p e}[cdMiss d i p z]

theorem live (z : Run d i p) (h : z ∈ support (play d i p)) :
    ∀ m ∈ z.2.1.2.2, i.allows (key d i p z) m = true ∧
      ∃ t a, (i.sign z.2.1.1 t m).1 = some a := by
  simp only [play,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨h,_,t,ht,n,_,rfl⟩ := h
  intro m hm
  obtain ⟨good,u,y,reply⟩ :=
    Issuance.genuine (signer d i) (policy d i) p.before h ht m hm
  refine ⟨good,u,?_⟩
  change (i.sign t.1 u m).1.map _ = some y at reply
  obtain ⟨a,ok,_⟩ := Option.map_eq_some_iff.mp reply
  exact ⟨a,ok⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
