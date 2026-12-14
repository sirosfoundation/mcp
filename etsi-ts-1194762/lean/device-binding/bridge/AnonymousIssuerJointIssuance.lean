-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointSetup

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (embed resolve_embed)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace IssuerReceipt

variable {bp2 : BlsG2} {honest controlled : Nat} {State A : Type}

/-- The installed domain is passed to the same guarded BBS operation in both
executions. The exponent callback is external, as in configuredCoreIssuer. -/
abbrev Exponent (L : Nat) := BLSScalar → BLSScalar → (Fin L → BLSScalar) → BLSScalar

/-- This reference issuer is parameterized by the scalar supplied by the
native public XMD program. It has no recorded reads or evidence checks. -/
noncomputable def directIssuer (base : BbsEphRequest limbs N L) (x d : BLSScalar)
    (e : Exponent L) : Issuer BLSScalar BlsG1 L where
  K := Unit
  keyGen := pure ()
  PK := BLSScalar
  pk _ := d
  sk _ := x
  dom := id
  sign _ m := checkedBbsSign base.generators d x (e x d m) m

variable (reg : Registry honest controlled) (schema : Schema L base.transfer.bx limbs)
variable (e : Exponent L)
variable (pre : Octets → BLSScalar → (Owner honest controlled → PublicKey) →
    OracleComp (IssueClient honest controlled L BlsG1) State)

local notation "Output" => (BLSScalar × State × List (Issuance reg schema))

noncomputable def directPhase (x : Scalar base bp2) (d : BLSScalar) :
    OracleComp MixedPublicReads Output := do
  let I := directIssuer base x.x d e
  let z ← (simulateQ (issueStep I () reg schema) (pre base.scope.issuerKey d reg.publicKey)).run []
  pure (d,z)

/-- Run the actual anonymous issuance handler with the public key returned
by provisioning. A failed provision aborts. A refused issuance stays in the
experiment, with its normal reply and no new entry in the issuer log. -/
noncomputable def atReceipt (x : Scalar base bp2) (cells : VerifierReadAlists) :
    OracleComp MixedPublicReads (Option Output) := do
  let setup := receiptSetup base bp2 cells
  match setup.provisionKey x.x with
  | none => pure none
  | some k =>
    let I := configuredCoreIssuer setup k (e k.scalar k.domain)
    let z ← (simulateQ (issueStep I () reg schema)
      (pre k.publicKey.wire k.domain reg.publicKey)).run []
    pure (some (k.domain,z))

private theorem atReceipt_eq (x : Scalar base bp2) (cells : VerifierReadAlists) :
    atReceipt reg schema e pre x cells =
      match issuerSetupScalar base cells with
      | none => pure none
      | some d => some <$> directPhase reg schema e pre x d := by
  have law := keyDomain x cells
  dsimp only at law
  unfold atReceipt
  dsimp only
  cases h : (receiptSetup base bp2 cells).provisionKey x.x with
  | none =>
    rw [h] at law
    cases h' : issuerSetupScalar base cells <;> rw [h'] at law
    cases law
  | some k =>
    rw [h] at law
    cases h' : issuerSetupScalar base cells <;> rw [h'] at law
    · cases law
    rename_i d
    change some (k.scalar, k.domain) = some (x.x, d) at law
    have parts := Prod.mk.inj (Option.some.inj law)
    have wire : k.publicKey.wire = base.scope.issuerKey := by
      change octets (encodeBlsG2Point (k.scalar • bp2 : BlsG2).val) = _
      rw [parts.1]
      exact x.wire
    dsimp only
    rw [wire]
    unfold directPhase
    simp only [map_bind,map_pure]
    rw [← parts.1, ← parts.2]
    rfl

theorem issuing_eq (x : Scalar base bp2) :
    (calls base >>= atReceipt reg schema e pre x) =
      (do let d ← domainRead base
          some <$> directPhase reg schema e pre x d) := by
  let consume : Option BLSScalar → OracleComp MixedPublicReads (Option Output) :=
    fun d? => match d? with
    | none => pure none
    | some d => some <$> directPhase reg schema e pre x d
  have h := congrArg (fun t => t >>= consume) (calls_domain base)
  simp only [bind_map_left] at h
  refine Eq.trans ?_ h
  exact bind_congr (atReceipt_eq reg schema e pre x)


/- The prior may both read public tables and hold private state. The key
draw is independent of the prior. No preselected domain enters the draw. -/
variable (prior : OracleComp MixedPublicReads A) (draw : ProbComp (Scalar base bp2))
variable (client : A → Octets → BLSScalar → (Owner honest controlled → PublicKey) →
    OracleComp (IssueClient honest controlled L BlsG1) State)

structure Trace (base : BbsEphRequest limbs N L) (bp2 : BlsG2)
    (reg : Registry honest controlled) (schema : Schema L base.transfer.bx limbs) (A State : Type) where
  priorState : A
  sample : Scalar base bp2
  priorReads : List PrefixHashRead
  reads : List PrefixHashRead
  cells : VerifierReadAlists
  result : Option (BLSScalar × State × List (Issuance reg schema))

local notation "T" => Trace base bp2 reg schema A State
local notation "Visible" => (A × Scalar base bp2 × Option Output)

noncomputable def joint :
    OracleComp MixedPublicReads T := do
  let a ← recordPrefix prior
  let x ← liftComp draw MixedPublicReads
  let pair ← recordPrefixFrom (calls base) a.2
  let result ← atReceipt reg schema e (client a.1) x pair.1
  pure ⟨a.1,x,a.2,pair.2,pair.1,result⟩

noncomputable def reference : OracleComp MixedPublicReads Visible := do
  let a ← prior
  let x ← liftComp draw MixedPublicReads
  let d ← domainRead base
  let out ← directPhase reg schema e (client a) x d
  pure (a,x,some out)

def forget (t : Trace base bp2 reg schema A State) : Visible :=
  (t.priorState, t.sample, t.result)

/-- Erasing the receipt preserves the entire pre-nonce program including
earlier reads, arbitrary issuance clients, their state and the actual log. -/
theorem joint_erase :
    forget reg schema <$> joint reg schema e prior draw client =
      reference reg schema e prior draw client := by
  unfold joint reference
  simp only [map_bind,map_pure,forget]
  conv_rhs => rw [← recordPrefix_forget prior, bind_map_left]
  apply bind_congr
  intro a
  apply bind_congr
  intro x
  have hh := issuing_eq reg schema e (client a.1) x
  rw [← recordPrefixFrom_forget_eq (calls base) a.2, bind_map_left] at hh
  have m := congrArg (fun z => (fun result => (a.1,x,result)) <$> z) hh
  simp only [map_bind,Functor.map_map] at m
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using m

/-- This is a joint law, with no restriction to successful results, for
the native memoized SHA and SHAKE game including any initial SHA cache. -/
theorem joint_marginal (cache : SharedShaXmd.Cache) :
    forget reg schema <$> runMixedPublic (joint reg schema e prior draw client) cache =ᵈ
      runMixedPublic (reference reg schema e prior draw client) cache := by
  apply runMixedPublic_map_law
  intro H sh
  rw [← joint_erase reg schema e prior draw client]
  simp only [fixedPublic,fixedMixedShake,simulateQ_map]
  exact EvalDistEq.rfl


/-- The selected domain is read from the recorded cells and every
successful issuance was under the very same domain. This is a property
of the reached trace, not an admission test on that trace. -/
def Aligned (t : Trace base bp2 reg schema A State) : Prop :=
  capture base t.reads = some t.cells ∧
  t.reads.length = t.priorReads.length + 3 ∧
  ∃ (k : ConfiguredBbsSigningKey (receiptSetup base bp2 t.cells))
    (state : State) (issued : List (Issuance reg schema)),
    (receiptSetup base bp2 t.cells).provisionKey t.sample.x = some k ∧
    k.scalar = t.sample.x ∧ k.publicKey.wire = base.scope.issuerKey ∧
    confirms t.cells k = true ∧
    t.result = some (k.domain,state,issued) ∧
    (∀ row ∈ issued, row.record.domain = k.domain) ∧
    ∀ H, Preserved t.reads H →
      k.domain = (bbsScalarView (toFieldWord (fixedExpand H
        (bytes (configuredDomainPayload base)) issuerDomainTag)) : BLSScalar)

theorem joint_aligned (t : T)
    (reached : t ∈ support (joint reg schema e prior draw client)) :
    Aligned reg schema t := by
  simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨a,_,x,_,⟨cells,reads⟩,got,out,issued,rfl⟩ := reached
  obtain ⟨captured,size,k,built,scalar,wire,checked,domain⟩ := installed_of_calls x a.2 got
  dsimp only [atReceipt] at issued
  rw [built] at issued
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at issued
  obtain ⟨⟨state,log⟩,ok,rfl⟩ := issued
  refine ⟨captured,size,k,state,log,built,scalar,wire,checked,rfl,?_,domain⟩
  let I := configuredCoreIssuer (receiptSetup base bp2 cells) k (e k.scalar k.domain)
  exact RegisteredIssuer.issueStep_domain I reg schema ()
    (client a.1 k.publicKey.wire k.domain reg.publicKey) [] (by simp) ok

/-- Neither exceptional provisioning nor a mismatched domain is hidden
by the probability bound. Their union has probability zero. -/
theorem joint_bad_zero (cache : SharedShaXmd.Cache) :
    Pr{let t ← runMixedPublic (joint reg schema e prior draw client) cache}[
      ¬ Aligned reg schema t] = 0 := by
  refine le_antisymm ?_ zero_le
  apply runMixedPublic_le_of_fixedPublic
  intro H sh
  exact (prEvent_mono_of_support _ _ (fun _ => False) (fun t reached h =>
    h (joint_aligned reg schema e prior draw client t (fixedPublic_support H sh _ reached)))).trans (by simp)


private theorem calls_fixed (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) :
    fixedPublic H sh (calls base) = pure (issuerSetupRows base H) := by
  have width : issuerDomainTag.size ≤ 255 := by decide
  simp only [calls, fixedPublic, fixedMixedShake, simulateQ_bind, simulateQ_spec_query,
    Signing.ReplayAuxiliary.resolve, Signing.Table.fixed, simulateQ_pure, pure_bind,
    issuerSetupRows, fixedSourceXmdReadTrace, ite_eq_right (Nat.not_lt.mpr width)]

/-- At each fixed table the actual domain and issuer records agree with
that table itself. Arbitrary earlier reads may hit any of these addresses. -/
theorem joint_fixed (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
    (t : T) (seen : t ∈ support (fixedPublic H sh (joint reg schema e prior draw client))) :
    t.cells = issuerSetupRows base H ∧
    ∃ (state : State) (issued : List (Issuance reg schema)),
      let d : BLSScalar := (bbsScalarView (toFieldWord (fixedExpand H
        (bytes (configuredDomainPayload base)) issuerDomainTag)) : BLSScalar)
      t.result = some (d,state,issued) ∧ ∀ row ∈ issued, row.record.domain = d := by
  have facts := joint_aligned reg schema e prior draw client t (fixedPublic_support H sh _ seen)
  have cells : t.cells = issuerSetupRows base H := by
    simp only [joint,fixedPublic_bind,mem_support_bind_iff] at seen
    obtain ⟨a,_,x,_,pair,read,out,_,last⟩ := seen
    change t ∈ support (pure ⟨a.1,x,a.2,pair.2,pair.1,out⟩ : ProbComp T) at last
    rw [support_pure,Set.mem_singleton_iff] at last
    subst t
    have fst : pair.1 ∈ support (fixedPublic H sh (calls base)) := by
      rw [← recordPrefixFrom_forget_eq (calls base) a.2]
      simp only [fixedPublic,fixedMixedShake,simulateQ_map,support_map]
      exact ⟨pair,read,rfl⟩
    rw [calls_fixed,support_pure,Set.mem_singleton_iff] at fst
    exact fst
  obtain ⟨_,_,k,state,issued,_,_,wire,_,reply,domains,_⟩ := facts
  have domain := k.domainRead
  change hash t.cells bbsDomainDst
    (bbsDomainPayload k.publicKey.wire (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some k.domain at domain
  rw [wire] at domain
  change issuerSetupScalar base t.cells = some k.domain at domain
  have eq := domain.symm.trans (congrArg (issuerSetupScalar base) cells)
  rw [issuerSetupScalar_read, issuerDomainRead_fixed] at eq
  dsimp only
  rw [← Option.some.inj eq]
  exact ⟨cells, state, issued, reply, domains⟩

end IssuerReceipt
end DeviceBinding.AnonymousEnrollment.Search.Runtime
