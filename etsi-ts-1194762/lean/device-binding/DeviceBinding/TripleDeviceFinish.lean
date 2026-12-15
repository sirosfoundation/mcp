-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleDeviceAttempt
import DeviceBinding.PSFourOwnFinish

/-! # The key-dependent four-entry wallet consumes the real issuer reply

The supported state comes from one signing call before the nonce. The
holder selects the registered context from its public key. The four
reads start on the whole cache of the device invocation, including any
unsuccessful internal trials. No signing secret or log enters finish.
The acceptance test retains the nonce point K of that invocation. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot
open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open Six (Provision request registered)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (pk : Issuer) (p : Provision) (d : {s : P256Scalar // s ≠ 0}) (n : PluginNonce)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => Answer 4
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => setup pk p
local notation "P₀" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Answer 4)) (Setup.Packet (registered p)))
local notation "pre" => HolderPorts.issuancePrefix P₀ (rawMessages d) after e base

def openTape (t : (Six.scalar p).Tape) : (S).C.Tape :=
  ⟨⟨t.two.opening,t.two.rerand,t.two.offset,t.two.mask,t.two.date⟩,t.mask⟩

abbrev Final (pk : Issuer) (p : Provision) (GT : Type) :=
  Option ((setup pk p).Packet × (Fin 4 → Answer 4)) × Cache (PSFour.Address GT 6 6 0) (Answer 4)

variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (Six.scalar p).Tape)
    (last : Cache Key (Answer 4)) (v : LocalReturn Six.request (context pk) cfg)
local notation "T" => openTape pk p t

noncomputable def finish : ProbComp (Final pk p GT) := do
  let q := (S).walletQueries e w n T p.cyclic v.msg v.head
  let (a,c) ← (simulateQ Socket.roImpl (WordReader.collect (R := A) q)).run (Six.carry last)
  pure (some ((S).walletPacket w n T p.cyclic v.msg v.head v.responses a,a),c)

def Good (x : Six.Prefix GT) (u : Final pk p GT) : Prop :=
  x.2.2.2 = [rawMessages d] ∧ x.2.2.1 = (fun _ => none) ∧ x.2.1.record = rawMessages d ∧
  x.2.1.key = pk ∧ pk = PS.publicKey p.base x.1 ∧
  ∃ (o : (S).Packet) (a : Fin 4 → A),
    u.1 = some (o,a) ∧
    (S).AcceptsPacket e Subtype.val (x.1,x.2.2.2,n,o,a) ∧
    (∀ i, u.2 ((S).keys e o i) = some (a i)) ∧
    o.scalar.digest = p.digest (bytes (envelope (context pk)
      (PS.commitments p.pg id (messages d) t.two.opening))) ∧
    o.scalar.nym = p.pm.scopePoint ∧
    ∀ other : Issuer, pk ≠ other →
      (installed (reps := cfg.reps) request (context other)).decodeMessage o.message.val = none

def SameReturn (u : Final pk p GT) (K : P256Point) (raw : ByteArray) : Prop :=
  (∀ i a, last i = some a → u.2 (.inr i) = some a) ∧
  ∃ o a, u.1 = some (o,a) ∧ o.message.val = raw ∧
    ((S).codec.nativeFirst o.message o.first).noncePoint = K

theorem finish_verified (x : Six.Prefix GT) (hx : x ∈ support pre)
    (key : x.2.1.key = pk) (keep : (Six.scalar p).keep t.mask = true)
    (K : P256Point) (raw : ByteArray)
    (sent : Supplied (cfg := cfg) request (context pk)
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw v)
    (other : ∀ j : Issuer, pk ≠ j →
      (installed (reps := cfg.reps) request (context j)).decodeMessage raw = none)
    {u : Final pk p GT} (hu : u ∈ support (finish pk p n e x.2.1 t last v)) :
    Good pk p d n e t x u ∧ SameReturn pk p last u K raw := by
  obtain ⟨sk,w,σ,log⟩ := x
  obtain ⟨_,hl,hσ,ρ,_,hw,hm,hk,_⟩ :=
    HolderPorts.supportedStart P₀ (rawMessages d) after e base (raw_admitted d) hx
  obtain ⟨hraw,hn,hp,env,hK,b,cell,tested⟩ := sent
  unfold finish at hu
  erw [mem_support_bind_iff] at hu
  obtain ⟨⟨a,c⟩,draw,hu⟩ := hu
  erw [support_pure,Set.mem_singleton_iff] at hu
  subst u
  let q := (S).walletQueries e w n T p.cyclic v.msg v.head
  obtain ⟨reads,old⟩ := WordReader.collect_run_support q (Six.carry last) draw
  change ∀ i, c (q i) = some (a i) at reads
  have preserve : ∀ i u, last i = some u → c (.inr i) = some u :=
    fun i u eq => old (.inr i) u eq
  have seen : a 3 = b := Option.some.inj ((reads 3).symm.trans (preserve _ _ cell))
  have valid : (S).C.Valid e w := hw.symm ▸
    (S).C.issuedValid e base (rawMessages d) (installed_key pk p d).2.1 sk ρ
  have linked : PS.commitments (S).C.pg (S).C.pos ((S).C.toConfig.fullVector w) (T).two.opening =
        (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).coreCommitments := by
    change PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening = _
    rw [hm,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    exact hp.symm
  have pass := (S).wallet_checks e w n T p.cyclic v.msg v.head v.responses a valid keep
    linked hn (by rw [seen]; exact tested)
  obtain ⟨coh,_,firstThree,dev⟩ := ((S).accepts e _ _).mp pass
  have readback := (S).wallet_reads e w n T p.cyclic v.msg v.head v.responses a valid
  refine ⟨⟨hl,hσ,hm,key,key.symm.trans hk,_,_,rfl,⟨coh,hk,rfl,firstThree,dev⟩,
    fun i => (congrArg c (readback i)).trans (reads i),?_,?_,?_⟩,⟨preserve,_,_,rfl,hraw,hK⟩⟩
  · exact congrArg p.digest env
  · change (S).C.polynomial (policy.encode ∘ w.record) = _
    rw [hm]
    exact (installed_key pk p d).2.2.2.2.2
  · exact hraw.symm ▸ other

end DeviceBinding.PSFour.Typed.ByIssuer
