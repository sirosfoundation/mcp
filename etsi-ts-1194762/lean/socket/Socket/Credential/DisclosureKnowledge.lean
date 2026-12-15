-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.DisclosurePrograms

/-! # Committed-disclosure knowledge from projected local knowledge

Use the same protocol, verifier, context, local statements and local
witnesses as in the completeness and privacy results. Run a public
prover once. Project it onto each local verification problem with its
actual tape. The local knowledge bounds must allow the public auxiliary
inputs of these projected provers. The binding client is given fresh
public generators and can sample the remaining public experiment.

This is conditional on access to local extractors in this experiment.
No assumption of prior issuance, simultaneous local success, or a full
PPT implementation of the component algorithms enters the algebra. -/

namespace Socket.Credential.Disclosure.Request

open Independent OracleComp OracleSpec ENNReal

variable {F G PK Cred Context Tape : Type} {L N P : ℕ} {Y : Fin (P+1) → Type}
  (X : Request F PK Cred Context L N P)

abbrev LocalReturn (i : Fin (P+1)) :=
  Option ((Fin (X.arity i) → F × F) × X.Secret i)

def toCore : X.LocalReturn 0 → X.scheme.Result
  | none => .inr ()
  | some (op,m,c) => .inl ⟨List.ofFn op,m,c⟩

def toPlugin [Zero G] (p : Fin P) :
    X.LocalReturn p.succ → ((X.frame Y (⟨0,0⟩ : PedGens G)).meaning p).Result
  | none => .inr ()
  | some (op,u) => .inl (List.ofFn op,u)

variable [Field F] [AddCommGroup G] [Module F G]

def Correct (pg : PedGens G) (pk : PK) (i : Fin (P+1)) (C : Fin N → G) (out : X.LocalReturn i) : Prop :=
  ∃ op u, out = some (op,u) ∧ X.Local pg pk i C op u

private theorem toListOpens {n : ℕ} {pg : PedGens G} {C : Fin n → G} {op : Fin n → F × F}
    (h : ∀ i, Opens pg (C i) (op i)) :
    List.Forall₂ (Opens pg) (List.ofFn C) (List.ofFn op) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp,fun i hi _ => ?_⟩
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  exact h ⟨i,by simpa only [List.length_ofFn] using hi⟩

theorem toCore_sound (pg : PedGens G) (pk : PK) (o : Output PK G N Y)
    (e : X.LocalReturn 0) (h : X.Correct pg pk 0 o.2.1 e) :
    (X.frame Y pg).CoreWitness pk o (X.toCore e) := by
  obtain ⟨op,u,rfl,opens,sig,disc,values⟩ := h
  have eq : List.map Prod.fst (List.ofFn op) = (List.ofFn X.committed).map u.1 := by
    rw [List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext values)
  exact ⟨⟨toListOpens opens,eq,disc,sig⟩,_,rfl⟩

theorem toPlugin_sound (pg : PedGens G) (pk : PK) (o : Output PK G N Y)
    (p : Fin P) (e : X.LocalReturn p.succ) (h : X.Correct pg pk p.succ o.2.1 e) :
    (X.frame Y pg).PluginWitness p o (X.toPlugin (G := G) (Y := Y) p e) := by
  obtain ⟨op,u,rfl,opens,condition⟩ := h
  refine ⟨⟨toListOpens opens,fun _ => ?_⟩,_,rfl⟩
  change X.predicate p ((List.ofFn op).map Prod.fst) u
  rw [List.map_ofFn]
  exact condition

/-- Return the actual credential, auxiliary witnesses and indexed
randomizers by a deterministic map on the local returns. -/
def assemble (pg : PedGens G) (o : Output PK G N Y) (e : X.scheme.Result)
    (r : (X.frame Y pg).Results) : Option (X.Witness × (Fin N → F)) :=
  ((X.frame Y pg).assembleWitness o e r).map fun u => (X.readWitness Y pg u,u.blind ∘ X.committed)

def Returned (pg : PedGens G) (pk : PK) (o : Output PK G N Y) (e : X.scheme.Result)
    (r : (X.frame Y pg).Results) : Prop :=
  ∃ w b, X.assemble pg o e r = some (w,b) ∧ X.Valid pk w ∧
    o.2.1 = commitments pg (w.messages ∘ X.committed) b

theorem explains_returned (pg : PedGens G) (pk : PK) (o : Output PK G N Y) (e : X.scheme.Result)
    (r : (X.frame Y pg).Results) (key : o.1 = pk)
    (h : (X.frame Y pg).ExplainsPublicly (X.publicRelation Y pg) o e r) :
    X.Returned pg pk o e r := by
  obtain ⟨u,hout,_,ok⟩ := h
  obtain ⟨sig,blind⟩ := X.readWitness_valid Y pg o u ok
  subst pk
  exact ⟨_,_,by rw [assemble,hout]; rfl,sig,blind⟩

namespace Protocol
variable {X} (A : X.Protocol G Y)

def one (pg : PedGens G) (pk : PK) (t : Layout.Transcript G N Y) (i : Fin (P+1)) : Prop :=
  ∃ y, t.2 = some y ∧ A.check i pg pk (X.publicInput i t.1) (y i)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem accepts_iff (pg : PedGens G) (pk : PK) (t : Layout.Transcript G N Y) :
    A.accepts pg pk t ↔ A.gate pg pk t.1 = true ∧ A.one pg pk t 0 ∧
      ∀ p : Fin P, A.one pg pk t p.succ := by
  constructor
  · rintro ⟨gate,y,hy,checks⟩
    exact ⟨gate,⟨y,hy,checks 0⟩,fun p => ⟨y,hy,checks p.succ⟩⟩
  · rintro ⟨gate,⟨y,hy,h₀⟩,modules⟩
    refine ⟨gate,y,hy,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact h₀
    | succ p =>
      obtain ⟨z,hz,hp⟩ := modules p
      cases Option.some.inj (hy.symm.trans hz)
      exact hp

/-- This tape supplies the projected provers' public setup and coins.
It must be available to each local extractor in the assumed games. -/
structure Prover (G PK Tape : Type) (N : ℕ) (Y : Fin (P+1) → Type) where
  setup : PedGens G → ProbComp (PK × Tape)
  prove : PedGens G → PK → Tape → Layout.Transcript G N Y

abbrev Readers (X : Request F PK Cred Context L N P) (G Tape : Type) (Y : Fin (P+1) → Type) :=
  (i : Fin (P+1)) → PedGens G → PK → Tape → Layout.Transcript G N Y → ProbComp (X.LocalReturn i)

variable (B : Prover G PK Tape N Y) (E : Readers X G Tape Y)

/-- The initial frame only fixes the types. All group operations use
the actual generators supplied by the binding experiment. -/
def projected : Projections (X.frame Y (⟨0,0⟩ : PedGens G)) Tape where
  setup := B.setup
  prove g pk t := (pk,B.prove g pk t)
  exterior g pk o := o.1 = pk ∧ A.gate g pk o.2.1 = true
  coreCheck g pk o := A.one g pk o.2 0
  pluginCheck p g pk o := A.one g pk o.2 p.succ
  core g pk t o := X.toCore <$> E 0 g pk t o.2
  plugin p g pk t o := X.toPlugin (G := G) (Y := Y) p <$> E p.succ g pk t o.2

variable (setupG : ProbComp (PedGens G))

local notation "D" => A.projected B E

/-- Local experiments run just the one extractor under evaluation. -/
def trial (i : Fin (P+1)) := do
  let z ← (D).original setupG
  Prod.mk z <$> E i z.1 z.2.1 z.2.2.1 z.2.2.2.2

noncomputable def localError (i : Fin (P+1)) : ℝ≥0∞ :=
  Pr{let z ← A.trial B E setupG i}[A.one z.1.1 z.1.2.1 z.1.2.2.2.2 i ∧
    ¬ X.Correct z.1.1 z.1.2.1 i z.1.2.2.2.2.1 z.2]

omit [Field F] [Module F G] in
theorem original_shape {z} (h : z ∈ support ((D).original setupG)) :
    z.1 ∈ support setupG ∧ z.2.2.2.1 = z.2.1 := by
  rw [Projections.original,mem_support_bind_iff] at h
  obtain ⟨pg,hpg,generated⟩ := h
  rw [Projections.originalAt,support_map] at generated
  obtain ⟨_,_,rfl⟩ := generated
  exact ⟨hpg,rfl⟩

theorem core_error :
    Pr{let z ← (D).coreTrial setupG}[(D).CoreMiss z.1 z.2] ≤ A.localError B E setupG 0 := by
  have eq : (D).coreTrial setupG =
      (fun z => (z.1,X.toCore z.2)) <$> A.trial B E setupG 0 := by
    simp only [Projections.coreTrial,trial,map_bind,Functor.map_map,Projections.readCore,projected]
    rfl
  rw [eq,prEvent_map]
  exact prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun ok => h.2 (X.toCore_sound z.1.1 z.1.2.1 z.1.2.2.2 z.2 ok)⟩)

theorem plugin_error (p : Fin P) :
    Pr{let z ← (D).pluginTrial setupG p}[(D).PluginMiss p z.1 z.2] ≤ A.localError B E setupG p.succ := by
  have eq : (D).pluginTrial setupG p =
      (fun z => (z.1,X.toPlugin (G := G) (Y := Y) p z.2)) <$> A.trial B E setupG p.succ := by
    simp only [Projections.pluginTrial,trial,map_bind,Functor.map_map,Projections.readPlugin,projected]
    rfl
  rw [eq,prEvent_map]
  exact prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun ok => h.2 (X.toPlugin_sound z.1.1 z.1.2.1 z.1.2.2.2 p z.2 ok)⟩)

variable [DecidableEq F] [DecidableEq G]

/-- The retained verifier is exactly the one used for completeness.
On the same run the assembled credential explains the full public
output, or a projected extractor misses, or the commitment challenger
receives two openings with different messages. -/
theorem knowledge (nonzero : ∀ pg ∈ support setupG, pg.Y1 ≠ 0) :
    (Prod.fst <$> (D).joint setupG =ᵈ (D).original setupG) ∧
    Pr{let z ← (D).joint setupG}[
      A.accepts z.1.1 z.1.2.1 z.1.2.2.2.2 ∧
      ¬ X.Returned z.1.1 z.1.2.1 z.1.2.2.2 z.2.1 z.2.2] ≤
      (∑ i, A.localError B E setupG i) + (D).bindingAdvantage setupG := by
  have rule := (D).projectedKnowledge setupG (X.publicRelation Y)
    (fun z hz h => ⟨nonzero z.1 (A.original_shape B E setupG hz).1,
      X.publicLayout Y z.1 z.2.1 z.2.2.2 h.1⟩)
    _ _ (A.core_error B E setupG) (A.plugin_error B E setupG)
  rw [Fin.sum_univ_succ]
  refine ⟨rule.1,(prEvent_mono_of_support _ _ _ ?_).trans rule.2⟩
  rintro ⟨z,e,r⟩ hz ⟨ok,miss⟩
  have h : z ∈ support ((D).original setupG) := by
    rw [← support_eq_of_evalDistEq rule.1,support_map]
    exact ⟨_,hz,rfl⟩
  have same := (A.original_shape B E setupG h).2
  obtain ⟨gate,head,tail⟩ := (A.accepts_iff _ _ _).mp ok
  exact ⟨⟨⟨same,gate⟩,head,tail⟩,fun win =>
    miss (X.explains_returned z.1 z.2.1 z.2.2.2 e r same win)⟩

end Protocol
end Socket.Credential.Disclosure.Request
