-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StagedEvidenceTrace
import RegisteredStagedSourceAuthentication

/-! Read support for one registered credential. ACL2 puts CD7 before the
second disclosure map. The staged reader preloads both map jobs before
CD7. First-match retention covers the trace even when their orders differ. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket OracleComp
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence

namespace Staged

/-- ep-retain-read-cells processes a support list in order, copying
the first matching pair, and skips absent keys. -/
def retainCells (table : VerifierReplyAlist) : List Octets → VerifierReplyAlist
  | [] => []
  | k :: ks => match table.lookup k with
    | none => retainCells table ks
    | some v => (k,v) :: retainCells table ks

theorem retainCells_lookup (table : VerifierReplyAlist) (support : List Octets)
    (key : Octets) (member : key ∈ support) {reply : Octets} (hit : table.lookup key = some reply) :
    (retainCells table support).lookup key = some reply := by
  induction support with
  | nil => simp at member
  | cons k ks ih =>
    by_cases h : key = k
    · subst k
      simp [retainCells, hit]
    · have kept := ih ((List.mem_cons.mp member).resolve_left h)
      rw [retainCells]
      split
      · exact kept
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr h]
        exact kept

private theorem lookup_key {cache : VerifierReplyAlist} {key reply : Octets}
    (hit : cache.lookup key = some reply) : key ∈ cache.map Prod.fst := by
  induction cache with
  | nil => cases hit
  | cons row rest ih =>
    obtain ⟨k,v⟩ := row
    by_cases h : key = k
    · simp [h]
    · simp [List.lookup, beq_eq_false_iff_ne.mpr h] at hit
      exact List.mem_cons_of_mem _ (ih hit)

inductive Port where
  | sha
  | shake

def keys : Port → VerifierReadAlists → List Octets
  | .sha, t => t.sha.map Prod.fst
  | .shake, t => t.shake.map Prod.fst

private theorem keys_append (p : Port) (a b : VerifierReadAlists) :
    keys p (a.append b) = keys p a ++ keys p b := by
  cases p <;> simp [keys, VerifierReadAlists.append]

def retain (table : VerifierReadAlists) (support : Port → List Octets) : VerifierReadAlists :=
  ⟨retainCells table.sha (support .sha), retainCells table.shake (support .shake)⟩

theorem retain_extends (table : VerifierReadAlists) (support : Port → List Octets)
    (covered : ∀ p, keys p table ⊆ support p) : (retain table support).Extends table :=
  ⟨fun k _ h => retainCells_lookup _ _ k (covered .sha (lookup_key h)) h,
   fun k _ h => retainCells_lookup _ _ k (covered .shake (lookup_key h)) h⟩

variable (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128)

/-- Adaptive XMD addresses, with no jobs for oversized domain separators. -/
def xmdKeys (p : Port) (job : SourceXmdJob) : List Octets :=
  keys p (verifierReadAlists (fixedSourceXmdReadTrace sha job.1 job.2))

private theorem jobs_keys (p : Port) (cache : VerifierReadAlists) (jobs : List SourceXmdJob) :
    keys p (fixedSourceXmdJobs sha cache jobs) = keys p cache ++ jobs.flatMap (xmdKeys sha p) := by
  induction jobs generalizing cache with
  | nil => simp [fixedSourceXmdJobs]
  | cons job jobs ih =>
    obtain ⟨m, dst⟩ := job
    rw [fixedSourceXmdJobs, ih, keys_append, List.flatMap_cons, List.append_assoc]
    rfl

def callKeys (p : Port) : DerivationCall → List Octets
  | .sha256 k => match p with | .sha => [octets k] | .shake => []
  | .shake128 k => match p with | .sha => [] | .shake => [octets k]
  | .xmd m dst => xmdKeys sha p (m,dst)

/-- Observation first, followed by transfer, SM bits, profile-dependent
PA requests, curve and link. The repeated SM input is intentional. -/
def deviceKeys (p : Port) (plan : SourceDeviceReadPlan) : List Octets :=
  let binding := bindingAddress (sha plan.key.1) plan.key.2
  let root := sha binding
  let observe := match p with
    | .sha => [octets plan.key.1, octets binding]
    | .shake => []
  observe ++ (plan.smBits root :: plan.challengeCalls root).flatMap (callKeys sha p)

private theorem fold_keys {A : Type} (p : Port)
    (step : VerifierReadAlists → A → VerifierReadAlists) (read : A → List Octets)
    (each : ∀ c a, keys p (step c a) = keys p c ++ read a)
    (cache : VerifierReadAlists) (items : List A) :
    keys p (items.foldl step cache) = keys p cache ++ items.flatMap read := by
  induction items generalizing cache with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, each, List.flatMap_cons, List.append_assoc]

private def request (p : Port) (key : Octets) : VerifierReads.Domain :=
  match p with
  | .sha => .inl ⟨key.toArray⟩
  | .shake => .inr ⟨key.toArray⟩

private def batch (q : Port) (input : List Octets) :=
  verifierReadAlists ((input.map (request q)).map
    (fun k => (⟨k, verifierReadAnswer sha xof k⟩ : (k : VerifierReads.Domain) × VerifierReads.Range k)))

deriving instance DecidableEq for Port

private theorem batch_keys (p q : Port) (input : List Octets) :
    keys p (batch sha xof q input) = if p = q then input else [] := by
  induction input with
  | nil => cases p <;> cases q <;> rfl
  | cons k ks ih =>
    have step : batch sha xof q (k :: ks) =
        (batch sha xof q [k]).append (batch sha xof q ks) := by
      cases q <;> rfl
    rw [step, keys_append, ih]
    cases p <;> cases q <;> rfl

private theorem device_keys (p : Port) (cache : VerifierReadAlists) (plan : SourceDeviceReadPlan) :
    keys p (fixedSourceDeviceReads sha xof cache plan) = keys p cache ++ deviceKeys sha p plan := by
  unfold fixedSourceDeviceReads deviceKeys
  dsimp only
  rw [fold_keys p _ (callKeys sha p) _ _ _, keys_append, List.append_assoc]
  · cases p <;> rfl
  · intro c call
    cases call with
    | sha256 key =>
      change keys p (SourceReaderStep.fixedBatch sha xof c [key.data.toList] []) = _
      unfold SourceReaderStep.fixedBatch
      rw [keys_append]
      have b := batch_keys sha xof p .sha [key.data.toList]
      cases p <;> exact congrArg (_ ++ ·) b
    | shake128 key =>
      change keys p (SourceReaderStep.fixedBatch sha xof c [] [key.data.toList]) = _
      unfold SourceReaderStep.fixedBatch
      rw [keys_append]
      have b := batch_keys sha xof p .shake [key.data.toList]
      cases p <;> exact congrArg (_ ++ ·) b
    | xmd m dst =>
      exact keys_append p c (verifierReadAlists (fixedSourceXmdReadTrace sha m dst))

private theorem schema_keys (p : Port) (input : List Octets) :
    keys p (SourceReaderStep.fixedBatch sha xof ⟨[],[]⟩ input []) =
    if p = .sha then input else [] := by
  let ks := input.map (request .sha)
  have eq : SourceReaderStep.fixedBatch sha xof ⟨[],[]⟩ input [] =
      batch sha xof .sha input := by
    change verifierReadAlists ((ks ++ []).map (fun q =>
      (⟨q, verifierReadAnswer sha xof q⟩ : (q : VerifierReads.Domain) × VerifierReads.Range q))) = _
    rw [List.append_nil]
    rfl
  rw [eq, batch_keys]

variable {A : Type}

/-- The public reader lists the schema key, BBS setup and CD7 jobs,
then the envelope's disclosure jobs, then all device slots and the
selected slot again. The registered schedule has one domain job
between two copies of the disclosure map jobs. -/
def support (run : StagedFullSourceProgram A) (p : Port) : List Octets :=
  let plan := run.credentials
  let schema := SourceReaderStep.fixedBatch sha xof ⟨[],[]⟩ plan.schemaKeys []
  let setup := fixedSourceXmdJobs sha schema plan.setup
  let cut := (plan.setup.length + 1) / 2
  let jobs := plan.setup.take cut ++ plan.challenge setup ++ plan.setup.drop cut
  let cred := fixedSourceCredentialReads plan sha xof ⟨[],[]⟩
  (if p = .sha then plan.schemaKeys else []) ++ jobs.flatMap (xmdKeys sha p) ++
    (run.devices cred).flatMap (deviceKeys sha p)

private theorem registered_order {X : Type} (maps : List X) (domain : X) (challenge : List X) :
    let setup := maps ++ [domain] ++ maps
    let cut := (setup.length + 1) / 2
    setup.take cut ++ challenge ++ setup.drop cut =
      maps ++ [domain] ++ challenge ++ maps := by
  intro setup cut
  have eq : cut = (maps ++ [domain]).length := by
    simp only [cut, setup, List.length_append, List.length_singleton]
    omega
  rw [eq]
  simp only [setup, List.take_left, List.drop_left]

/-- For the registered single-credential plan the split in support is
exactly after the domain. The second map batch is the envelope pass. -/
theorem registered_jobs {limbs count L : Nat} (r : BbsEphRequest limbs count L)
    (parsed : Option PresentationReadback) (setupCache : VerifierReadAlists) :
    let plan := registeredSourceCredentialPlan r parsed
    let credential := parsed.bind fun frame => frame.credentials[r.layout.credentialIndex]?
    let maps := (credential.map (·.disclosed)).getD [] |>.map (fun word => (bytes word, disclosureOctetsTag))
    let cut := (plan.setup.length + 1) / 2
    plan.setup.take cut ++ plan.challenge setupCache ++ plan.setup.drop cut =
      maps ++ [(bytes (configuredDomainPayload r), bytes bbsDomainDst)] ++
        plan.challenge setupCache ++ maps := by
  intro plan credential maps
  exact registered_order maps (bytes (configuredDomainPayload r), bytes bbsDomainDst) _

private theorem reordered {X Y : Type} (head : List X) (batch extra : List Y)
    (tail : List X) (cut : Nat) (f : Y → List X) :
    head ++ batch.flatMap f ++ extra.flatMap f ++ tail ⊆
      head ++ (batch.take cut ++ extra ++ batch.drop cut).flatMap f ++ tail := by
  intro x hx
  have split : x ∈ batch.flatMap f ↔
      x ∈ (batch.take cut).flatMap f ∨ x ∈ (batch.drop cut).flatMap f := by
    rw [← List.mem_append, ← List.flatMap_append, List.take_append_drop]
  simp only [List.flatMap_append, List.mem_append, split] at hx ⊢
  tauto

theorem support_covers (run : StagedFullSourceProgram A) (p : Port) :
    keys p (run.fixedAcquire sha xof) ⊆ support sha xof run p := by
  unfold StagedFullSourceProgram.fixedAcquire support
  dsimp only
  rw [fold_keys p _ (deviceKeys sha p) (device_keys sha xof p)]
  unfold fixedSourceCredentialReads
  dsimp only
  rw [jobs_keys, jobs_keys, schema_keys]
  exact reordered _ _ _ _ _ _

/-- The two alists actually retained by the finite support operation.
Either table may contain repeated addresses. -/
def joint (run : StagedFullSourceProgram A) : VerifierReadAlists :=
  retain (run.fixedAcquire sha xof) (support sha xof run)

theorem joint_extends (run : StagedFullSourceProgram A) (target : A → ByteArray)
    (registered : run.registered = true) :
    (joint sha xof run).Extends
      (verifierReadAlists (verifierReadTrace sha xof (run.readTarget target))) := by
  rw [← acquired_trace sha xof run target registered]
  exact retain_extends _ _ (support_covers sha xof run)

end Staged

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
