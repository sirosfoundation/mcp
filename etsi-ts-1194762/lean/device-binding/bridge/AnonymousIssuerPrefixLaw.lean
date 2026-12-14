-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerPrefixCache
import DeviceBinding.AnonymousRegisteredIssuerPhysicalPrefixGame

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace JointRegistration

variable {L limbs N honest controlled : Nat} {Nonce State : Type}
variable (root : BbsEphRequest limbs N L)

private def readSetup (k : ByteArray) : OracleComp Raw BindingDigest :=
  Raw.query (.inr (replayAddress 0 k))

/-- Record the actual four registration calls before the issuer and
device setup. The list is newest first, like the rest of the prefix. -/
def setupRaw : OracleComp Raw (Parameters × List PrefixHashRead) := do
  let ks := registeredSchemaAddress root.scope.issuerSchema
  let name ← readSetup ks
  let k0 := b0Key (bytes (configuredDomainPayload root)) issuerDomainTag
  let b0 ← readSetup k0
  let k1 := blockKey b0.val 1 issuerDomainTag
  let b1 ← readSetup k1
  let k2 := blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag
  let b2 ← readSetup k2
  pure (⟨name,(bbsScalarView (toFieldWord (output b1 b2)) : BLSScalar)⟩,
    [.sha k2 b2, .sha k1 b1, .sha k0 b0, .sha ks name])

theorem setupRaw_budget :
    IsQueryBoundP (setupRaw root) (fun q => q.isRight = true) 4 := by
  simp [setupRaw,readSetup,isQueryBoundP_query_bind_iff]

def setupLaw := runPublic (setupRaw root) (fun _ => none)

private theorem agreesSHA {reads : List PrefixHashRead} {sha : Cache} {shake : LocalShakeCache}
    (ok : PrefixCacheAgrees reads sha shake) (msg : ByteArray) (w : BindingDigest) :
    PrefixCacheAgrees (.sha msg w :: reads)
      (Function.update sha (replayAddress 0 msg) (some w)) shake := by
  refine ⟨?_,?_,ok.shake⟩
  · intro j
    by_cases same : j = msg
    · subst j
      simp [PrefixHashRead.shaAt]
    · have diff : replayAddress 0 j ≠ replayAddress 0 msg := by
        intro eq
        exact same ((replayAddress_eq_iff 0 0 j msg).1 eq).2
      simpa only [Function.update_of_ne diff, PrefixHashRead.shaAt, ite_eq_right same] using ok.base j
  · intro k outside
    have diff : k ≠ replayAddress 0 msg := fun eq => outside ⟨msg,eq.symm⟩
    simpa only [Function.update_of_ne diff] using ok.outside k outside

private theorem entered {prior : List PrefixHashRead} {sha : Cache}
    (ok : PrefixCacheAgrees prior sha (fun _ => none))
    {k : ByteArray} {z : BindingDigest × Cache}
    (seen : z ∈ support (runPublic (readSetup k) sha)) :
    PrefixCacheAgrees (.sha k z.1 :: prior) z.2 (fun _ => none) ∧
      ∀ H, IssuerReceipt.Preserved (.sha k z.1 :: prior) H →
        H k = z.1 ∧ IssuerReceipt.Preserved prior H := by
  have old : PrefixHashRead.shaAt k prior = none ∨ PrefixHashRead.shaAt k prior = some z.1 := by
    rw [← ok.base]
    simp only [readSetup,runPublic,simulateQ_spec_query,Signing.Table.impl,StateT.run] at seen
    cases cell : sha (replayAddress 0 k) with
    | none => exact Or.inl rfl
    | some w =>
      simp only [cell,support_pure,Set.mem_singleton_iff] at seen
      subst z
      exact Or.inr rfl
  constructor
  · simp only [readSetup,runPublic,simulateQ_spec_query,Signing.Table.impl,StateT.run] at seen
    cases cell : sha (replayAddress 0 k) with
    | none =>
      simp only [cell,support_map] at seen
      obtain ⟨w,_,rfl⟩ := seen
      exact agreesSHA ok k w
    | some w =>
      simp only [cell,support_pure,Set.mem_singleton_iff] at seen
      subst z
      have ok' := agreesSHA ok k w
      rw [← cell,Function.update_eq_self] at ok'
      exact ok'
  · intro H keep
    have current := keep k z.1 (by simp [PrefixHashRead.shaAt])
    refine ⟨current,?_⟩
    intro m v h
    by_cases same : m = k
    · subst m
      rw [h] at old
      simp only [reduceCtorEq, false_or, Option.some.injEq] at old
      exact current.trans old.symm
    · exact keep m v (by simpa only [PrefixHashRead.shaAt,ite_eq_right same] using h)

theorem setupLaw_live (a : (Parameters × List PrefixHashRead) × Cache)
    (ha : a ∈ support (setupLaw root)) :
    PrefixCacheAgrees a.1.2 a.2 (fun _ => none) ∧ a.1.2.length = 4 ∧
      ∀ H, IssuerReceipt.Preserved a.1.2 H → a.1.1 = atTable root H := by
  simp only [setupLaw,setupRaw,rawRun_bind,mem_support_bind_iff] at ha
  obtain ⟨n,hn,z,hz,x,hx,y,hy,last⟩ := ha
  simp only [runPublic,simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at last
  subst a
  obtain ⟨a1,e1⟩ := entered PrefixCacheAgrees.empty hn
  obtain ⟨a2,e2⟩ := entered a1 hz
  obtain ⟨a3,e3⟩ := entered a2 hx
  obtain ⟨a4,e4⟩ := entered a3 hy
  refine ⟨a4,rfl,?_⟩
  intro H keep
  obtain ⟨b2,kept3⟩ := e4 H keep
  obtain ⟨b1,kept2⟩ := e3 H kept3
  obtain ⟨b0,kept1⟩ := e2 H kept2
  have name := (e1 H kept1).1
  simp only [atTable, fixedExpand, name, b0, b1, b2]


theorem prefix_run (keys : Fin honest → EnrollmentSecret) (logs : Logs honest) :
    MultiUser.run keys (prefixReads root (replayAddress 0)) logs =
    (fun z => (z.1,logs)) <$> setupRaw root := by
  simp only [prefixReads,fetch,setupRaw,readSetup,MultiUser.run,simulateQ_bind,
    simulateQ_pure,simulateQ_spec_query,StateT.run,map_bind,map_pure]
  rfl

variable (select : Parameters → Session L limbs N honest controlled Nonce State)
  [SampleableType Nonce] (p : Profile) (S T U V : Nat)

/-- The four calls are part of the one experiment. The continuation
starts with the resulting cache and the actual derived parameters. -/
theorem experiment_setup :
    experiment p S T U V root select = (do
      let keys ← sampleHonestKeys honest
      let a ← setupLaw root
      let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (MultiUser.run keys (play (select a.1.1) p S T U V (honestPublicKey ∘ keys))
          (fun _ => [])) a.2
      pure (⟨a.1.1,z⟩ : History select)) := by
  have mapped {A B : Type} (keys : Fin honest → EnrollmentSecret) (f : A → B)
      (P : OracleComp (Ports honest) A) (logs : Logs honest) :
      MultiUser.run keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> MultiUser.run keys P logs := by
    simp only [MultiUser.run,simulateQ_map,StateT.run_map]
  simp only [experiment,physical,playJoint,MultiUser.run_bind,prefix_run,mapped,setupLaw,
    Signing.Table.run,runPublic,simulateQ_bind,simulateQ_map,StateT.run_bind,StateT.run_map,
    Functor.map_map,bind_map_left,map_bind,bind_pure_comp]

end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime
