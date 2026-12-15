-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.InstalledSystem

/-! # One proof system for the joint credential relation

The composed verifier gets one public parameter tuple and a public
statement consisting of a request index and issuer public key. The
witness is one authenticated vector with all requested predicate
witnesses. Commitments and local proofs are the proof object.

Both setup algorithms run before receiving the statement. In particular
the simulator gets neither the signed vector nor the openings. The
real and simulated setup laws, including all public coordinates, occur
in the statistical comparison. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Composite

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G)

abbrev Witness := Σ x, (m.request x).Witness

local notation "PP" => U × Parameters S
local notation "Claim" => I × PK
local notation "Output" => (Fin N → G) × Parameters Y
local notation "Wit" => Witness m

def task : Individual.Task Unit PP Claim Output Wit where
  setup _ := do
    let u ← c.setup
    Prod.mk u <$> packages (k.params u)
  check _ p x y := accepted (m.request x.1) (m.system x.1) p.1 x.2
    (y.1,Independent.zip p.2 y.2)
  relation _ x w := ∃ v, w = ⟨x.1,v⟩ ∧ (m.request x.1).Valid x.2 v

def publish (z : U × Transcript N G S Y) : PP × Output :=
  ((z.1,fun i => (z.2.2 i).1),z.2.1,fun i => (z.2.2 i).2)

def prove (p : PP) (x : Claim) (w : Wit) : ProbComp Output := do
  let r ← c.tape N p.1
  let q := m.request w.1
  let v := view q c p.1 w.2 r
  let y ← packages (fun i => (m.system w.1).prove p.1 x.2 i (p.2 i) (q.publicInput i v)
    (openings q w.2 r i) (q.secrets w.2 i))
  pure (v,y)

variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (d : ∀ i, Installed m c i (f i))

def protocol (dummy : F) : SystemProof (task m c) where
  setup := (task m c).setup ()
  independent _ := EvalDistEq.rfl
  prove p _ x w := prove m c p x w
  simulated := do
    let u ← c.setup
    Prod.mk u <$> packages (fun i => (d i).proof.simulated)
  simulate p _ x := do
    let v ← (c.withDummy dummy).zeros N p.1
    let y ← packages (fun i =>
      (simulation m c d x.1).prove p.1 x.2 i (p.2 i) ((m.request x.1).publicInput i v))
    pure (v,y)

variable (dummy : F) (x : I) (pk : PK)

theorem real (w : (m.request x).Witness) :
    (protocol m c d dummy).honest () (x,pk) ⟨x,w⟩ =
      publish <$> present (m.request x) c (m.system x) pk w := by
  simp only [SystemProof.honest,protocol,task,packet,prove,present,presentAt,
    twoStage,m.same,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rfl

theorem simulated :
    (protocol m c d dummy).fake () (x,pk) =
      publish <$> simulate (m.request x) (c.withDummy dummy) (simulation m c d x) pk := by
  simp only [SystemProof.fake,protocol,packet,simulate,simulateAt,
    twoStage,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rfl

theorem check (z : U × Transcript N G S Y) :
    (task m c).check () (publish z).1 (x,pk) (publish z).2 ↔
      accepted (m.request x) (m.system x) z.1 pk z.2 := Iff.rfl

theorem complete (h : ∀ i, (d i).proof.Complete) :
    (protocol m c d dummy).Complete := by
  rintro ⟨⟩ ⟨x,pk⟩ _ ⟨w,rfl,ok⟩
  rw [real,prEvent_map]
  exact perfect (m.request x) c (m.system x) pk (fun u _ =>
    individualPerfect m c d h x pk u) w ok

theorem failure (ε : Fin (P+1) → ℝ≥0∞) (h : ∀ i, (d i).proof.Failure (ε i)) :
    (protocol m c d dummy).Failure (∑ i, ε i) := by
  rintro ⟨⟩ ⟨x,pk⟩ _ ⟨w,rfl,ok⟩
  rw [real,prEvent_map]
  exact completeness (m.request x) c (m.system x) pk ε (fun u _ =>
    individualFailure m c d ε h x pk u) w ok

theorem privacy (δ : Fin (P+1) → ℝ≥0∞) (h : ∀ i, (d i).proof.Private (δ i))
    (hide : c.PublicHiding) : (protocol m c d dummy).Private (∑ i, δ i) := by
  rintro ⟨⟩ ⟨x,pk⟩ _ ⟨w,rfl,ok⟩
  rw [real,simulated]
  exact (distance_map _ _ _).trans (privacy_public_hiding (m.request x) c (m.system x)
    (simulation m c d x) pk dummy δ (fun u _ => individualPrivate m c d δ h x pk u) hide w ok)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Composite
