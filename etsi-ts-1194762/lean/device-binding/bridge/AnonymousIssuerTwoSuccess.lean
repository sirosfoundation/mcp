-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerTwoPreparation

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 350000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {honest controlled : Nat} {Nonce State : Type}
variable {root : BbsEphRequest limbs N L} [SampleableType Nonce]
variable (select : Parameters → Session L limbs N honest controlled Nonce State) (p : Profile)

private theorem openReached {A : Type} (P : OracleComp Raw A) (a : A)
    (seen : a ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none))) :
    a ∈ support P := by
  rw [Signing.Table.run,support_map] at seen
  obtain ⟨z,got,rfl⟩ := seen
  exact reached_of_simulateQ_run _ _ _ got

theorem single_reached (keys : Fin honest → EnrollmentSecret) (z : View select)
    (seen : (keys,z) ∈ support (traced root p select)) :
    z.2 ∈ support (registeredSetup (select z.1).I (select z.1).schema (select z.1).choose
        (select z.1).pre (honestPublicKey ∘ keys) >>=
      registeredFirst (select z.1).I (select z.1).schema (select z.1).wallet p
        (encodedRegisteredReader (select z.1).spec (select z.1).I
          (fun n => ((select z.1).encode n).val) (select z.1).req (select z.1).source)) := by
  rw [traced,mem_support_bind_iff] at seen
  obtain ⟨ks,_,out⟩ := seen
  rw [support_map] at out
  obtain ⟨v,hv,eq⟩ := out
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have reached := openReached _ _ hv
  rw [support_map] at reached
  obtain ⟨raw,hraw,rfl⟩ := reached
  have native : raw.1 ∈ support (single p root select (honestPublicKey ∘ ks)) :=
    reached_of_simulateQ_run _ _ _ hraw
  rw [single,mem_support_bind_iff] at native
  obtain ⟨t,_,ht⟩ := native
  rw [support_map] at ht
  obtain ⟨obs,hobs,eq⟩ := ht
  rw [← eq]
  rw [firstOnly,clientProgram,support_map] at hobs
  obtain ⟨x,hx,rfl⟩ := hobs
  exact reached_of_simulateQ_run _ _ _ hx

namespace Deployment
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable (d : Deployment root Nonce GT) (other : Fin 2 → Fin L → BLSScalar)
variable (keys : Secrets) (t : Parameters)

/-- The two attestations are separate successful records under the exact
same sampled issuer and table domain, with the enrolled signed vectors. -/
def Issued (reg : Registry 2 0) (issued : List (Issuance reg d.schema)) (replies : Credentials) : Prop :=
  ∃ (x : IssuerReceipt.Scalar root d.bp2) (sa sb : BlsG1 × BLSScalar)
    (a b : Issuance reg d.schema),
    x ∈ support d.draw ∧
    issued = [b,a] ∧ a.owner = .inl 0 ∧ b.owner = .inl 1 ∧
    a.record.domain = t.domain ∧ b.record.domain = t.domain ∧
    a.record.messages = d.messages other keys 0 ∧ b.record.messages = d.messages other keys 1 ∧
    replies = (some sa,some sb) ∧
    SigEq root.generators t.domain x.x a.record.messages sa.1 sa.2 ∧
    SigEq root.generators t.domain x.x b.record.messages sb.1 sb.2

omit [SampleableType Nonce] in
theorem issued_of_prefix (good : ¬d.incomplete other keys t)
    (out : Option (PublicPrefix d.schema (d.issuer t).PK BlsG1 WalletState 2 0))
    (seen : out ∈ support (publicPrefix (d.issuer t) d.schema (chooseNone t)
      (fun _ => d.before other t) (publicKeys keys))) :
    ∃ c, out = some c ∧ c.issuerKey = d.publicAt t ∧ c.domain = t.domain ∧
      c.walletState.1 = c.registry.publicKey ∧
      d.Issued other keys t c.registry c.issued c.walletState.2 := by
  obtain ⟨reg,hr⟩ := twoKeys_register_of_distinct keys (fun dup => good (.inl dup))
  change register (publicKeys keys) Fin.elim0 = some reg at hr
  have own (i : Fin 2) : reg.publicKey (.inl i) = publicKeys keys i := by
    unfold register at hr
    dsimp only at hr
    split at hr
    · cases Option.some.inj hr
      rfl
    · cases hr
  simp only [publicPrefix,chooseNone,pure_bind,hr,mem_support_bind_iff] at seen
  obtain ⟨x,hx,state,hs,eq⟩ := seen
  have k : x ∈ support d.draw := mem_support_of_mem_support_liftComp MixedPublicReads _ _ hx
  have nz : x.x ≠ 0 := by
    intro zero
    exact x.valid (by rw [zero,zero_smul]; rfl)
  let m := fun i => enrolledMessages d.schema (reg.publicKey (.inl i)) (other i)
  have me (i) : m i = d.messages other keys i := by simp only [m,own,messages]
  have guards (i : Fin 2) : d.exponent x.x t.domain (m i) ≠ 0 ∧
      x.x + d.exponent x.x t.domain (m i) ≠ 0 ∧ Bm root.generators t.domain (m i) ≠ 0 := by
    rw [me]
    exact ⟨fun h => good (.inr (.inr ⟨x,k,i,.inl h⟩)),
      fun h => good (.inr (.inr ⟨x,k,i,.inr h⟩)),
      fun h => good (.inr (.inl ⟨i,h⟩))⟩
  have signs (i : Fin 2) := checkedBbsSign_success root.generators t.domain x.x
    (d.exponent x.x t.domain (m i)) (m i) nz
    (guards i).1 (guards i).2.1 (guards i).2.2
  obtain ⟨a,b,alice,bob,adom,bdom,amsg,bmsg,run⟩ :=
    issueBoth_exact (d.issuer t) x reg d.schema other _ _ (signs 0).1 (signs 1).1
  simp only [before,simulateQ_map,StateT.run_map,run,map_pure,support_pure,Set.mem_singleton_iff] at hs
  subst state
  rw [support_pure,Set.mem_singleton_iff] at eq
  subst out
  refine ⟨_,rfl,d.key_public t x,rfl,rfl,x,_,_,a,b,k,rfl,alice,bob,adom,bdom,
    amsg.trans (me 0),bmsg.trans (me 1),rfl,?_,?_⟩
  · rw [amsg]
    exact (signs 0).2
  · rw [bmsg]
    exact (signs 1).2


variable [DecidableEq GT] (ports : PortsFor d) (wallet : Holder Nonce)
local notation "sel" => d.two other ports p wallet

/-- Internal preparation success. No condition on the later verifier
or on presentation success enters this event. -/
def Prepared (z : View sel) : Prop :=
  ∃ o, z.2 = some o ∧ o.issuerKey = d.publicAt z.1 ∧ o.issuerDomain = z.1.domain ∧
    ∃ replies, d.Issued other keys z.1 o.registry o.issued replies

theorem prepared_of_clean (z : View sel)
    (seen : (keys,z) ∈ support (traced root p sel))
    (clean : ¬d.incomplete other keys z.1) :
    d.Prepared p other keys ports wallet z := by
  obtain ⟨t,view⟩ := z
  have reached := single_reached sel p keys ⟨t,view⟩ seen
  rw [mem_support_bind_iff] at reached
  obtain ⟨stage,setup,after⟩ := reached
  rw [registeredSetup,mem_support_bind_iff] at setup
  obtain ⟨⟨ctx,reads⟩,prefixSeen,next⟩ := setup
  have prior : ctx ∈ support (publicPrefix (d.issuer t) d.schema (chooseNone t)
      (fun _ => d.before other t) (publicKeys keys)) := by
    rw [← recordPrefix_forget (publicPrefix (d.issuer t) d.schema (chooseNone t)
      (fun _ => d.before other t) (publicKeys keys)), support_map]
    exact ⟨(ctx,reads),reached_of_simulateQ _ _ prefixSeen,rfl⟩
  obtain ⟨c,eq,key,dom,_,issued⟩ := d.issued_of_prefix other keys t clean ctx prior
  subst ctx
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at next
  obtain ⟨n,_,rfl⟩ := next
  simp only [registeredFirst,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at after
  obtain ⟨⟨wire,logs⟩,_,obs,_,rfl⟩ := after
  exact ⟨_,rfl,key,dom,c.walletState.2,issued⟩


/-- Both registration failures and refusals under the two real BBS calls
are charged without any normalization by the probability of preparation. -/
theorem preparation_bound (last : root.scope.issuerSchema.getLast? = some 0)
    (Q : root.generators.Q1 ≠ 0) :
    Pr{let z ← traced root p sel}[¬d.Prepared p other z.1 ports wallet z.2] ≤
      d.preparationLoss other := by
  let bad (w : Secrets × Parameters) := d.incomplete other w.1 w.2
  have law := (traced_setup root p sel).prEvent_eq bad
  rw [prEvent_map] at law
  refine le_trans ?_ (law.trans_le (d.incomplete_le other last Q))
  exact prEvent_mono_of_support _ _ _
    (fun z hz h => by
      by_contra good
      exact h (d.prepared_of_clean p other z.1 ports wallet z.2 hz good))

def Retained (z : View sel) : Prop := ∃ o, z.2 = some o ∧ o.Accepts

/-- This quantity is deliberately exposed, not assumed small. It measures
actual subsequent failure on prepared accounts, including wallet aborts
represented by rejected bytes and rejection by the retained reader. -/
noncomputable def afterPreparationLoss : ENNReal :=
  Pr{let z ← traced root p sel}[
    d.Prepared p other z.1 ports wallet z.2 ∧ ¬d.Retained p other ports wallet z.2]

/-- Joint decomposition on the unconditioned registered run. The same
loss carries over to the original retained by the physical search. -/
theorem retained_bound (S T U V : Nat) (last : root.scope.issuerSchema.getLast? = some 0)
    (Q : root.generators.Q1 ≠ 0) :
    Pr{let z ← experiment p S T U V root sel}[¬d.Retained p other ports wallet (retain sel z)] ≤
      d.preparationLoss other + d.afterPreparationLoss p other ports wallet := by
  have law := (marginal p S T U V root sel).prEvent_eq (fun z => ¬d.Retained p other ports wallet z)
  rw [prEvent_map, ← traced_original, prEvent_map] at law
  rw [law]
  refine le_trans ?_ (add_le_add (d.preparation_bound p other ports wallet last Q) le_rfl)
  unfold afterPreparationLoss
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono_of_support
  intro z _ h
  by_cases good : d.Prepared p other z.1 ports wallet z.2
  · exact Or.inr ⟨good,h⟩
  · exact Or.inl good


/-- The signer side condition is stated on actual enrolled vectors,
rather than as a success or probability hypothesis. -/
def SafeExponent : Prop :=
  ∀ (x : IssuerReceipt.Scalar root d.bp2), x ∈ support d.draw →
    ∀ (keys : Secrets) (i : Fin 2) (domain : BLSScalar),
      let e := d.exponent x.x domain (d.messages other keys i)
      e ≠ 0 ∧ x.x + e ≠ 0

omit [SampleableType Nonce] [DecidableEq GT] in
theorem guarded_preparationLoss (safe : d.SafeExponent other) :
    d.preparationLoss other ≤ 3 * (2 ^ 254 : ENNReal)⁻¹ := by
  have expZero : d.exponentLoss other = 0 := by
    refine prEvent_eq_zero_of_forall_not _ _ ?_
    rintro z ⟨x,hx,i,bad⟩
    exact bad.elim (safe x hx z.1 i z.2.domain).1 (safe x hx z.1 i z.2.domain).2
  have card : (2 ^ 254 : ENNReal) ≤ ((p256Order - 1 : Nat) : ENNReal) := by
    exact_mod_cast (show 2 ^ 254 ≤ p256Order - 1 by decide)
  unfold preparationLoss
  rw [expZero,add_zero]
  have hi := IssuerReceipt.numeratorLoss_le
  refine le_trans (add_le_add (ENNReal.inv_le_inv.mpr card) (add_le_add hi hi)) ?_
  rw [show (3:ENNReal) = 1 + (1 + 1) by norm_num,add_mul,add_mul,one_mul]

theorem retained_guarded (S T U V : Nat) (last : root.scope.issuerSchema.getLast? = some 0)
    (Q : root.generators.Q1 ≠ 0) (safe : d.SafeExponent other) :
    Pr{let z ← experiment p S T U V root sel}[¬d.Retained p other ports wallet (retain sel z)] ≤
      3 * (2 ^ 254 : ENNReal)⁻¹ + d.afterPreparationLoss p other ports wallet :=
  (d.retained_bound p other ports wallet S T U V last Q).trans
    (add_le_add (d.guarded_preparationLoss other safe) le_rfl)

end Deployment
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
