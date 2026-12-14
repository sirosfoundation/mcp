-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointTrials

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open SharedShaReplay.FourEntry.PublicFour.FieldCells
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 320000
set_option maxRecDepth 8200

variable {limbs n L k : Nat} {State : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (profile : Profile)
variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : Before L State)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (G : PublicShake)
variable (template : AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (wallet : State → AnnexPresentationRequest → OracleComp RawSHA Presentation)
variable (view : BLSScalar → (Fin L → BLSScalar) → Option Signature)
variable (fits : base.transfer.bc ≤ 384) (width : template.nonce.size = 32)

local notation "Prefix" => setup base bp2 key pol sign pre
local notation "At(" x ")" => atSetup base template cred x
local notation "Req(" x ")" => requestAt template cred x
local notation "Key(" x ")" => installed base bp2 key template cred x
local notation "RunWallet(" x ")" => wallet (Record.state x) Req(x)
local notation "Client(" x ")" => client (profile := profile) (At(x)) date pm pairing bp2
  (pure ()) (fun _ => Key(x)) (fun _ => view (Record.domain x)) (ConfiguredBbsSigningKey.publicKey (Key(x)))
  key.point nondegenerate G Req(x) RunWallet(x)
local notation "Verified" => (fun x : Record L State => Result (At(x)) date pm)
local notation "Transcript" => Saved Verified
local notation "Accept(" z ")" => score (profile := profile) (At(Sigma.fst z)) date pm pairing bp2 fits (Prod.snd (Sigma.snd z))
local notation "Payload(" z ")" => scalarMessage (At(Sigma.fst z)) date pm pairing bp2 (Prod.snd (Sigma.snd z))
local notation "Frame(" z ")" => deviceFrame (At(Sigma.fst z)) date pm Req(Sigma.fst z) width (Prod.snd (Sigma.snd z))
local notation "Post" => (fun x : Record L State => Client(x))
local notation "Joined" => both Prefix Post

local notation "Messages" => (fun z : Transcript => Payload(z))
local notation "Frames" => (fun z : Transcript => Frame(z))
local notation "Scores" => (fun z : Transcript => Accept(z))
local notation "Devices" => selected Joined Frames
local notation "Config" => DeviceConfig.mk G profile limbs base.transfer.reps base.transfer.bc fits

/-- Count actual issuer requests, including refused calls. This follows
the handler on a single table. The raw SHA port and the issuer interface
are separate, so reading SHA does not count as an issuer request. -/
inductive IssuerCalls (policy : RegisteredIssuerPolicy L) (signer : Signer L) (H : PublicSHA) :
    OracleComp (Issuance L) State → Issued L → State × Issued L → ℕ → Prop
  | done (v : State) (log : Issued L) : IssuerCalls policy signer H (pure v) log (v,log) 0
  | lookup (a : ByteArray) (k : BindingDigest → OracleComp (Issuance L) State)
      {log result t} (next : IssuerCalls policy signer H (k (H a)) log result t) :
      IssuerCalls policy signer H ((Issuance L).query (.inl a) >>= k) log result t
  | issue (M : Message L) (k : Option Signature → OracleComp (Issuance L) State)
      {log result t}
      (next : let r := run (issueCall policy signer M) H
              IssuerCalls policy signer H (k r) (remember M r log) result t) :
      IssuerCalls policy signer H ((Issuance L).query (.inr M) >>= k) log result (t+1)

theorem issuer_calls (policy : RegisteredIssuerPolicy L) (signer : Signer L) (H : PublicSHA)
    (P : OracleComp (Issuance L) State) (log : Issued L)
    (s : ℕ) (bound : IsQueryBoundP P (fun t => t.isRight = true) s) :
    let r := run (issueRun policy signer P log) H
    ∃ t ≤ s, IssuerCalls policy signer H P log r t ∧ r.2.length ≤ log.length + t := by
  induction P using OracleComp.inductionOn generalizing log s with
  | pure v => exact ⟨0,Nat.zero_le _,.done v log,le_rfl⟩
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    cases q with
    | inl a =>
      simp at bound
      rw [issueRun_read]
      obtain ⟨t,le,proof,len⟩ := ih (H a) log _ (bound _)
      exact ⟨t,le,.lookup _ _ proof,len⟩
    | inr M =>
      simp at bound
      rw [issueRun_reply]
      let r := run (issueCall policy signer M) H
      obtain ⟨t,le,proof,len⟩ := ih r (remember M r log) _ (bound.2 r)
      have incr : (remember M r log).length ≤ log.length + 1 := by cases r <;> simp [remember]
      refine ⟨t+1,by omega,.issue _ _ proof,?_⟩
      exact len.trans (by omega)

/-- Count the issuer requests of one complete joint evaluation, against
its actual signed log, sampled schema and domain. -/
theorem joined_issuer_calls (s : ℕ)
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s) (H : PublicSHA) :
    let x := (run Joined H).1
    ∃ t ≤ s, IssuerCalls pol (sign key.scalar x.domain) H (pre x.schema x.domain) []
      (x.state,x.signed) t ∧ x.signed.length ≤ t := by
  rw [both_exact,setup_exact]
  simpa only [List.length_nil,Nat.zero_add] using
    issuer_calls pol (sign key.scalar _) H (pre _ _) [] s (issues _ _)

variable {d m : ℕ} (C : Cover d) (number : Coordinate d ≃ Fin m)
variable (h s b q : ℕ)
    (early : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) h)
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s)
    (cost : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) b)
    (late : ∀ state req, IsQueryBoundP (wallet state req) (fun _ => True) q)

local notation "PostCost" => (q + (limbs * base.transfer.reps + 19 + nativePaQueries profile))
local notation "Total" => ((4+h+s*b) + PostCost)
local notation "Budget" => joined_budget base date pm pairing bp2 profile key pol sign pre nondegenerate
  G template cred wallet view h s b q early issues cost late

variable (outside : PublicSHA)

/-- The physical coordinates used on the actual random table are exactly
the four candidate addresses that the prefix veto tests. -/
theorem picked_address (sel : Selection C outside Devices) (c : Words m) (z : Transcript) (i : Fin 4) :
    address C number (pick C number outside Messages Devices sel z i) =
    pivot (PublicFour.sha C number outside c) Messages Devices z i := by
  cases i using Fin.lastCases with
  | last =>
    rw [pivot, Fin.snoc_last]
    exact device_address C number outside Messages Devices sel z c
  | cast j =>
    rw [pivot, Fin.snoc_castSucc]
    exact scalar_address C number outside Messages Devices sel z j c

include late in
/-- Equality for every proposed alternative, including a failed one.
On a free pivot no issuer call is needed to evaluate that alternative.
The resumed client is over RawSHA alone, with no live signing port. -/
theorem joined_resume_cost (sel : Selection C outside Devices) (c : Words m) (i : Fin 4) (w : BindingDigest) :
    let H := PublicFour.sha C number outside c
    let a := run Joined H
    let j := pick C number outside Messages Devices sel a i
    let next := PublicFour.sha C number outside (Function.update c j w)
    ¬ Prior (pivot H Messages Devices a i) a.2.1 →
    run Joined next = (⟨a.1,a.2.1,run (Client(a.1)) next⟩ : Transcript) ∧
    IsQueryBoundP (Client(a.1)) (fun _ => True) PostCost := by
  intro H a j next free
  constructor
  · have eq : next = Function.update H (pivot H Messages Devices a i) w := by
      unfold next j
      rw [PublicFour.update,picked_address]
    rw [eq]
    exact (resume_at Prefix Post H a rfl _ w free).2.2
  · exact client_cost (profile := profile) (At(a.1)) date pm pairing bp2 (pure ())
      (fun _ => Key(a.1)) (fun _ => view a.1.domain) (ConfiguredBbsSigningKey.publicKey (Key(a.1)))
      key.point nondegenerate G Req(a.1) RunWallet(a.1) q (late _ _)

include early issues cost late in
/-- Physical evaluations in the unmodified search include the original
and rejected alternatives. Charging the full per-run issuer allowance to
every evaluation gives a conservative upper bound even at a prior hit. -/
theorem joined_search_cost (sel : Selection C outside Devices) :
    let calls := expRuns (joint C number outside Messages Devices sel Joined Scores)
    calls ≤ 1 + ((Total+4 : ℕ) : ℝ≥0∞) ∧
    calls * s ≤ (1 + ((Total+4 : ℕ) : ℝ≥0∞)) * s := by
  have count := (four_first_accepting C number outside Messages Devices sel Joined Scores
    Config 0 Budget).2.2
  exact ⟨count,mul_le_mul_left count _⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
