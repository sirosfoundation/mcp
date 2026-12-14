-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerStagedSearch
import AnonymousIssuerPrefixLaw

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary ENNReal
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace Staged

variable {L limbs N honest controlled : Nat} {Nonce State : Type} [SampleableType Nonce]
variable (root : BbsEphRequest limbs N L)
variable (select : Parameters → Session L limbs N honest controlled Nonce State)
    (b : Session L limbs N honest controlled Nonce State)
    (p : Profile) (S T U V : Nat) (keys : Fin honest → EnrollmentSecret)

set_option quotPrecheck false
local notation "Start" => registeredSearchSetupRaw b.spec b.I b.schema b.choose b.pre
  (Nonce := Nonce) keys (fun _ => [])
local notation "Finish" => registeredSearchAfter b.spec b.I b.v b.parsed b.req b.source
  b.schema b.wallet b.encode keys p S T U V
local notation "Pin" => ExtendedPin.probe b.spec b.I b.req b.source b.v b.parsed b.schema
  b.choose b.pre b.wallet b.encode
local notation "Probe(" c ")" => fieldProbe (Session.spec c) (Session.I c) (Session.v c)
  (Session.parsed c) (Session.req c) (Session.source c) (Session.schema c) (Session.choose c)
  (Session.pre c) (Session.wallet c) (Session.encode c) keys (fun _ => []) p S T U V

/-- The two registered diagnostics on the same row schedule. Definitionally
equal to the joint issuer bridge's ordinary projection. -/
def flags (initial : Cache) (prior : List PrefixHashRead) :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (Start >>= fun st => registeredSearchReport b.spec (Finish st) p S T U V (st.1.1.2 ++ prior)) initial

private theorem table_bind {A B : Type} (P : OracleComp Raw A) (f : A → OracleComp Raw B) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (P >>= f) initial =
      (runPublic P initial >>= fun a => Signing.Table.run (fun _ => $ᵗ BindingDigest) (f a.1) a.2) := by
  simp only [Signing.Table.run,runPublic,simulateQ_bind,StateT.run_bind,map_bind]

private theorem pin_law (initial : Cache) (prior : List PrefixHashRead) :
    (fun z => z.2.1) <$> flags b p S T U V keys initial prior =ᵈ
      Pin prior initial keys (fun _ => []) p S T U V := by
  unfold flags ExtendedPin.probe registeredSearchSetupRaw
  rw [table_bind,map_bind]
  apply _root_.EvalDistEq.bind_right
  intro st
  refine (registeredSearchReport_prior b.spec (Finish st.1) p S T U V
    (st.1.1.1.2 ++ prior) st.2).trans ?_
  unfold registeredSearchAfter
  rcases st.1.1.1.1 with _ | ⟨ctx,n⟩ <;> exact EvalDistEq.rfl

private theorem field_law (initial : Cache) (prior : List PrefixHashRead) :
    (fun z => z.2.2) <$> flags b p S T U V keys initial prior =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (Probe(b)) initial := by
  have erase : Signing.Table.run (fun _ => $ᵗ BindingDigest) (Probe(b)) initial =
      Prod.snd <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report b.spec (Start >>= Finish) id p S T U V) initial := by
    simp only [fieldProbe,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
    rfl
  unfold flags
  rw [table_bind,map_bind,erase,registeredFieldB0Report_afterPrefix,map_bind]
  apply _root_.EvalDistEq.bind_right
  intro st
  have field := (registeredSearchReport_field b.spec (Finish st.1) p S T U V
    (st.1.1.1.2 ++ prior) st.2).map Prod.snd
  rw [Functor.map_map] at field
  exact field

/-- A pointwise prior-read charge on the very cache which selected the
session. Repeated setup reads are allowed and count towards the cap. -/
theorem both_prior_le (prior : List PrefixHashRead) (initial : Cache)
    (ok : PrefixCacheAgrees prior initial (fun _ => none))
    (fitI : limbs * b.spec.transfer.reps ≤ 65536)
    (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses b.spec b.I b.v b.parsed b.req tail)
    (encodeInj : Function.Injective b.encode)
    (sameNonce : ∀ p pk n, (b.req p pk (b.encode n).val).nonce = (b.encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (qKeys qIssue h s r : Nat)
    (keyBound : IsQueryBoundP (b.choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (b.pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (b.wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (b.wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (b.source p pk (b.encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (point : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue + prior.length
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    Pr{let z ← flags b p S T U V keys initial prior}[z.2.1 = true] ≤
      (qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal))) := by
  have law := (pin_law b p S T U V keys initial prior).prEvent_eq (fun flag => flag = true)
  rw [prEvent_map] at law
  rw [law]
  exact ExtendedPin.probe_bound b.spec b.I b.req b.source b.v b.parsed b.schema b.choose b.pre b.wallet
    b.encode prior initial ok keys (fun _ => []) p S T U V tail addresses encodeInj sameNonce pairing bp2
    fitI qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point

/-- Average the field flag only after including setup in the raw program.
This includes collisions between registration and later field probes. -/
theorem both_field_le
    (shape : ∀ t, (select t).spec.transfer = root.transfer)
    (qKeys qIssue h s r : Nat)
    (keyBound : ∀ t, IsQueryBoundP ((select t).choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ t pk owners, IsQueryBoundP ((select t).pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((select t).source p pk ((select t).encode n).val wire)
      (fun _ => True) r) :
    let Q := 4 + ((qKeys + qIssue + registeredSearchRowsSHA root p S T U V h s r) + registeredFieldB0Extra p U)
    Pr{let flag ← (setupLaw root >>= fun a =>
      (fun z => z.2.2) <$> flags (select a.1.1) p S T U V keys a.2 a.1.2)}[flag = true] ≤
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro Q
  let probe := fun a : Parameters × List PrefixHashRead => Probe(select a.1)
  have budget : IsQueryBoundP (setupRaw root >>= probe) rawShaQuery Q := by
    have four : IsQueryBoundP (setupRaw root) rawShaQuery 4 := by
      exact IsQueryBoundP.of_imp (fun q hq => by cases q <;> simp_all only [rawShaQuery,Sum.isRight])
        (setupRaw_budget root)
    apply isQueryBoundP_bind four
    intro a _
    let c := select a.1
    have bh := probe_budget c.spec c.I c.v c.parsed c.req c.source c.schema c.choose
      c.pre c.wallet c.encode keys (fun _ => []) p S T U V qKeys qIssue h s r
      (keyBound a.1) (issueBound a.1) (walletBound a.1) (signBound a.1) (sourceBound a.1)
    have transfer : c.spec.transfer = root.transfer := shape a.1
    simpa only [registeredSearchRowsSHA,registeredSearchNativeReadCap,transfer] using bh
  have law : (setupLaw root >>= fun a =>
      (fun z => z.2.2) <$> flags (select a.1.1) p S T U V keys a.2 a.1.2) =ᵈ
      Prod.fst <$> runPublic (setupRaw root >>= probe) (fun _ => none) := by
    rw [rawRun_bind,map_bind]
    apply _root_.EvalDistEq.bind_right
    intro a
    exact field_law (select a.1.1) p S T U V keys a.2 a.1.2
  rw [law.prEvent_eq,prEvent_map]
  refine (prEvent_mono_of_support _ _ _ (fun z hz hit => ?_)).trans
    (ordinarySha_representative_birthday _ _ (distinctShaBudget_of_rawCount _ _ budget ∅))
  rw [rawRun_bind,mem_support_bind_iff] at hz
  obtain ⟨a,_,seen⟩ := hz
  let c := select a.1.1
  exact probe_collision c.spec c.I c.v c.parsed c.req c.source c.schema c.choose c.pre c.wallet c.encode
    keys (fun _ => []) p S T U V a.2 z seen hit

end Staged

end
end DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
