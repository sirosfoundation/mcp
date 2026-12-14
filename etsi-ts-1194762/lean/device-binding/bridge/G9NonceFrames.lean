-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointWireReadback
import DeviceBinding.SharedShaReplayMessage

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

variable {limbs n L k : Nat} {State : Type}
variable (base : BbsEphRequest limbs n L) (date : DateRangePortConfig n)
variable (pm : PolynomialPseudonymPortConfig n k)

/-- The nonce carried by a registered scalar payload. Only the public arities
and the two plugin configurations are fixed. In particular the BBS request,
context, issuer domain and all three announcements may vary. -/
def ScalarFitsNonce (L : ℕ) (date : DateRangePortConfig n) (pm : PolynomialPseudonymPortConfig n k)
    (i : Fin 3) (text nonce : ByteArray) : Prop :=
  Fin.cases
    (∃ (r : BbsPortRequest L n) (s : BbsPortStatement L n) (a : BbsPortFirst n) (ctx : Octets),
      L ≤ 128 ∧ nonce.size ≤ 64 ∧ r.header = framePresentationHeader (octets nonce) ctx ∧
        text = bbsPortPayload r s a)
    (Fin.cases
      (∃ (s : DateRangePortStatement) (a : DateRangePortFirst date.digitCount),
        text = date.payload s a ∧ bytes s.nonce.val = nonce)
      (fun _ => ∃ (s : PolynomialPseudonymPortStatement k) (a : Pseudonym.First BlsG1 k),
        text = pm.payload s a ∧ bytes s.nonce.val = nonce)) i

private theorem scalar_unique (i : Fin 3) (text u v : ByteArray)
    (hu : ScalarFitsNonce L date pm i text u) (hv : ScalarFitsNonce L date pm i text v) : u = v := by
  fin_cases i
  · obtain ⟨r,s,a,ctx,bound,wu,rh,rt⟩ := hu
    obtain ⟨r',s',a',ctx',_,wv,rh',rt'⟩ := hv
    have heads := (bbsPortPayload_inj_headers _ _ bound (rt.symm.trans rt')).2.2
    have width (w : ByteArray) (h : w.size ≤ 64) : (octets w).length < 256 ^ 4 :=
      (octets_length_byteArray _).trans_lt (h.trans_lt (by decide))
    have same := (framePresentationHeader_inj (width u wu) (width v wv)
      (rh.symm.trans (heads.trans rh'))).1
    simpa only [bytes_octets] using congrArg bytes same
  · obtain ⟨s,a,eq,hn⟩ := hu
    obtain ⟨t,b,eq',hn'⟩ := hv
    have he := (date.payload_inj (eq.symm.trans eq')).1
    subst t
    exact hn.symm.trans hn'
  · obtain ⟨s,a,eq,hn⟩ := hu
    obtain ⟨t,b,eq',hn'⟩ := hv
    have he := (pm.payload_inj (eq.symm.trans eq')).1
    subst t
    exact hn.symm.trans hn'

/-- A single raw SHA input can be charged against the union of the three
scalar B0 addresses and the device signing message. Neither the previous
SHA reply nor any post-nonce public table occurs in this test. -/
def FitsNonce (L : ℕ) (date : DateRangePortConfig n) (pm : PolynomialPseudonymPortConfig n k)
    (address nonce : ByteArray) : Prop :=
  (∃ (i : Fin 3) (text : ByteArray),
    readAuthenticationB0 address = some (mixedScalarDST i, text) ∧ ScalarFitsNonce L date pm i text nonce) ∨
  (readAuthenticationB0 address = none ∧
    ∃ fields, readMessageFields address = some fields ∧ bytes fields.nonce = nonce)

private theorem distinct_tags : Function.Injective mixedScalarDST := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem fitsNonce_unique (address u v : ByteArray)
    (hu : FitsNonce L date pm address u) (hv : FitsNonce L date pm address v) : u = v := by
  rcases hu with ⟨i,t,h,hu⟩ | ⟨h,f,r,hu⟩ <;> rcases hv with ⟨j,s,e,hv⟩ | ⟨e,g,q,hv⟩
  · obtain ⟨tag,txt⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans e))
    have ij := distinct_tags tag
    subst j s
    exact scalar_unique date pm i t u v hu hv
  · cases h.symm.trans e
  · cases h.symm.trans e
  · have fg := Option.some.inj (r.symm.trans q)
    subst g
    exact hu.symm.trans hv

/-- Without injectivity, the charged set lies in one fibre of the encoder. -/
theorem fitsNonce_fibre {Nonce : Type} (encode : Nonce → ByteArray) (address : ByteArray) (u : Nonce)
    (hu : FitsNonce L date pm address (encode u)) :
    ∀ v, FitsNonce L date pm address (encode v) → encode v = encode u :=
  fun _ hv => fitsNonce_unique date pm address _ _ hv hu

/-- A nonempty match set is the complete encoder fibre of any witness. -/
theorem fitsNonce_fibre_iff {Nonce : Type} (encode : Nonce → ByteArray) (address : ByteArray) (u v : Nonce)
    (hu : FitsNonce L date pm address (encode u)) :
    FitsNonce L date pm address (encode v) ↔ encode v = encode u :=
  ⟨fitsNonce_fibre date pm encode address u hu v, fun same => same.symm ▸ hu⟩

theorem fitsNonce_card {Nonce : Type} [Fintype Nonce] (encode : Nonce → ByteArray)
    (inj : Function.Injective encode) (address : ByteArray) :
    (Finset.univ.filter fun u => FitsNonce L date pm address (encode u)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  exact inj (fitsNonce_unique date pm address _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)

/-- It suffices that the encoder has no collision on the matching inputs.
Any violation exhibits two distinct sampled values at the same encoding. -/
theorem fitsNonce_card_or_collision {Nonce : Type} [Fintype Nonce] (encode : Nonce → ByteArray)
    (address : ByteArray) :
    (Finset.univ.filter fun u => FitsNonce L date pm address (encode u)).card ≤ 1 ∨
      ∃ u v, u ≠ v ∧ encode u = encode v ∧ FitsNonce L date pm address (encode u) := by
  by_cases small : (Finset.univ.filter fun u => FitsNonce L date pm address (encode u)).card ≤ 1
  · exact Or.inl small
  right
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  have matched := (Finset.mem_filter.mp hu).2
  exact ⟨u,v,ne,fitsNonce_unique date pm address _ _ matched (Finset.mem_filter.mp hv).2,matched⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)

section Parsed

local notation "Orig(" H ")" => (fun o : RegisteredWireOutput base date pm H => RegisteredWireOutput.original o)
local notation "Wide(" H ")" => (fun o : RegisteredWireOutput base date pm H => RegisteredWireOutput.width o)
local notation "Ports(" H ")" => registeredScalarPorts base pairing bp2
  (Orig(H)) (Wide(H)) date pm (originalScalarReads base date pm H)

/-- These are exactly the three challenge payloads read from this original
presentation, including the recomputed commitments. -/
theorem registered_scalar_fits (H : PublicSHA) (o : RegisteredWireOutput base date pm H) (i : Fin 3) :
    FitsNonce L date pm (b0Key (rolePayload (Ports(H)) i.castSucc o) (mixedScalarDST i)) o.request.nonce := by
  refine Or.inl ⟨i, _, (readAuthenticationB0_spec _ _ _).mpr ⟨?_,rfl⟩, ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  fin_cases i
  · let r := Ports(H) 0
    exact ⟨(atNonce base o.request.nonce).bbsPortRequest, BbsPortStatement.ofNative L n o.output.bbs.statement,
      r.fs.firstMsg (r.statement o) (r.proof o), base.scope.context, base.width, o.width, rfl, rfl⟩
  · let r := Ports(H) 1
    exact ⟨r.statement o, r.fs.firstMsg (r.statement o) (r.proof o), rfl,
      (originalScalarReads base date pm H).dateNonce o⟩
  · let r := Ports(H) 2
    exact ⟨r.statement o, r.fs.firstMsg (r.statement o) (r.proof o), rfl,
      (originalScalarReads base date pm H).pseudonymNonce o⟩

variable {profile : Profile}
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable (shake : ByteArray → Prefix128)
variable (request : AnnexPresentationRequest) (P : OracleComp RawSHA Presentation)
variable (width : request.nonce.size = 32)

local notation "ClientRun" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate shake request P
local notation "Frames" => deviceFrame base date pm request width
local notation "Messages" => scalarMessage base date pm pairing bp2
local notation "Seen" => Result base date pm

/-- Every parsed observation of the physical client identifies the request
nonce in each of the four physical addresses. The device nonce is decoded
from the actual signed bytes, independently of the holder nonce. -/
theorem parsed_nonce_frames (H : PublicSHA) (a : Seen)
    (reached : a = run ClientRun H) (present : a ≠ none) :
    (∀ i, FitsNonce L date pm (b0Key (Messages a i) (mixedScalarDST i)) request.nonce) ∧
      FitsNonce L date pm (Frames a).key.1 request.nonce := by
  subst a
  rw [client_exact] at present ⊢
  cases emitted : run P H with
  | none => rw [emitted] at present; exact (present rfl).elim
  | some pair =>
    obtain ⟨env,input⟩ := pair
    rw [emitted] at present
    simp only [Option.bind] at present ⊢
    cases parsed : readRegisteredWireOutput base date pm (parseAt base H env) request env input with
    | none => rw [parsed] at present; exact (present rfl).elim
    | some o =>
      obtain ⟨hr,he,_⟩ := readRegisteredWireOutput_inputs base date pm (parseAt base H env) parsed
      constructor
      · intro i
        have h := registered_scalar_fits base date pm pairing bp2 _ o i
        rw [hr] at h
        exact h
      · refine Or.inr ⟨deviceMessage_not_b0 _ _ _, ?_⟩
        have addr := deviceAddress (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
          nondegenerate shake request width H env o he hr
        have keyEq := congrArg Prod.fst (Sum.inr.inj addr)
        obtain ⟨eph, _, frame⟩ := o.output.originalMessageFrame
        refine ⟨_, (congrArg readMessageFields keyEq.symm).trans (readMessageFields_frame frame), ?_⟩
        simp [annexDeviceMessageFields, bytes_octets, atNonce, hr]

end Parsed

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
local notation "Accept(" z ")" => score (profile := profile) (At((z).1)) date pm pairing bp2 fits (z).2.2
local notation "Payload(" z ")" => scalarMessage (At((z).1)) date pm pairing bp2 (z).2.2
local notation "Frame(" z ")" => deviceFrame (At((z).1)) date pm Req((z).1) width (z).2.2
local notation "Post" => (fun x : Record L State => Client(x))
local notation "Joined" => both Prefix Post

/-- The nonce is supplied by the template before replacing any issuer
material. The addresses are those selected from the actual joined run. -/
theorem joined_nonce_frames (H : PublicSHA) (z : Transcript) (got : z = run Joined H)
    (scored : Accept(z) = true) :
    (∀ i, FitsNonce L date pm (b0Key (Payload(z) i) (mixedScalarDST i)) template.nonce) ∧
      FitsNonce L date pm (Frame(z)).key.1 template.nonce := by
  have observed : z.2.2 = run (Client(z.1)) H := by rw [got,both_exact]
  have present : z.2.2 ≠ none := by intro h; rw [h] at scored; cases scored
  exact parsed_nonce_frames (profile := profile) (At(z.1)) date pm pairing bp2 (pure ())
    (fun _ => Key(z.1)) (fun _ => view (Record.domain z.1)) (Key(z.1)).publicKey key.point
    nondegenerate G Req(z.1) RunWallet(z.1) width H z.2.2 observed present

/-- A fixed earlier input matching any of the four physical addresses
can be charged to the same nonce test, without summing over roles. -/
theorem joined_nonce_hit (H : PublicSHA) (z : Transcript) (got : z = run Joined H)
    (scored : Accept(z) = true) (address : ByteArray)
    (hit : (∃ i, address = b0Key (Payload(z) i) (mixedScalarDST i)) ∨ address = (Frame(z)).key.1) :
    FitsNonce L date pm address template.nonce := by
  obtain ⟨hs,hd⟩ := joined_nonce_frames base date pm pairing bp2 profile key pol sign pre nondegenerate
    G template cred wallet view fits width H z got scored
  rcases hit with ⟨i,rfl⟩ | rfl
  · exact hs i
  · exact hd

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
