-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmState
import DeviceBinding.PMDirect

/-! # A perfect honest typed variant using the nonidentity PM sampler

The credential, range, pseudonym proofs, three addresses and verifier
are unchanged. Only the law of the PM mask changes. The proof does not
replace a failed run by a conditional success. It constructs every
accepted mask by a field calculation on the new coins. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Q" => C.queries e w nonce digest
local notation "A" => C.answer w nonce digest
local notation "Trial" => Result GT L N D k Msg
local notation "PairView" => BbsDate.Decorated (PSDate.Packet L N D Msg)
local notation "Draw" => PMDirect.Coins BLSScalar k

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _
variable (h : 1 ≤ k)

def drawTape (t : C.toConfig.Tape) (r : Draw) : C.Tape :=
  ⟨t,PMDirect.mask h C.pm.scopeScalar r⟩

theorem always_keep (op : C.pm.scopePoint ≠ 0) (t : C.toConfig.Tape) (r : Draw) :
    C.keep (C.drawTape h t r).mask = true := by
  let s : Pseudonym.Statement BLSScalar BlsG1 k :=
    ⟨C.pm.scopePoint,C.pm.scopeScalar,C.pm.basePoint,0,0⟩
  apply decide_eq_true
  exact PMDirect.nonzero C.pg s h r op

noncomputable def directTapes : ProbComp C.Tape := do
  let t ← C.toConfig.tapes
  let r ← $ᵗ Draw
  pure (C.drawTape h t r)

theorem direct_support (op : C.pm.scopePoint ≠ 0) {t : C.Tape}
    (ht : t ∈ support (C.directTapes h)) : C.keep t.mask = true := by
  simp only [directTapes,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ht
  obtain ⟨a,_,b,_,rfl⟩ := ht
  exact C.always_keep h op a b

/-- All tapes give a successful verified packet for every fixed total
oracle. Neither an identity PM abort nor a retry is possible. -/
theorem pointwise (ok : C.Valid e w) (t : C.toConfig.Tape) (r : Draw)
    (oracle : Address GT L N D → FieldWord) :
    ∃ o, C.wallet e w nonce digest (C.drawTape h t r) cyclic oracle = some o ∧
      (C.setting e).accepts o (fun i => oracle ((C.setting e).hashOf i o)) = true ∧
      o.1.issuer = w.key ∧ o.1.nonce = nonce ∧ o.1.nym = C.nym w := by
  let u := C.drawTape h t r
  let a := C.answer w nonce digest u cyclic (oracle ∘ Q u cyclic)
  have out : C.wallet e w nonce digest u cyclic oracle = some a :=
    ite_eq_left (C.always_keep h ok.op t r)
  exact ⟨a,out,C.wallet_ok e w nonce digest u cyclic ok oracle out⟩

noncomputable def directAttach (z : BlsG1) (o : PairView) : ProbComp (Option Decor) := do
  let c ← $ᵗ FieldWord
  let r ← $ᵗ Draw
  let s := C.pm.native ⟨o.1.commitments ∘ C.pm.positions,z,o.1.digest,o.1.nonce⟩
  pure (some (join o z c (PMDirect.publicResponse s h (scalarAnswer c) r)))

theorem direct_attach_law (ok : C.Valid e w) (t : C.toConfig.Tape) (a b : FieldWord) :
    (do
      let r ← $ᵗ Draw
      let c ← $ᵗ FieldWord
      pure (if C.keep (C.drawTape h t r).mask then
        some (A (C.drawTape h t r) cyclic (words a b c)) else none)) =ᵈ
      C.directAttach h (C.nym w) (C.toConfig.answer w nonce digest t cyclic
        (PSDate.Config.words a b)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right ($ᵗ FieldWord) fun c => ?_
  let o := C.toConfig.answer w nonce digest t cyclic (PSDate.Config.words a b)
  let render (u : Pseudonym.Openings BLSScalar k) := some (join o (C.nym w) c u)
  have hw := C.validWitness e w nonce digest ⟨t,0⟩ ok
  have law := (PMDirect.response_law C.pg _ h hw (scalarAnswer c)).map render
  rw [Functor.map_map,Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at law
  simp only [C.always_keep h ok.op,ite_true]
  exact law

noncomputable def directPlay : ProbComp (Option V) :=
  C.directTapes h >>= C.fresh e w nonce digest cyclic

noncomputable def directSim (p : Public L D Msg) : ProbComp (Option V) :=
  Option.map (C.display e) <$>
    (C.toConfig.simulate p.two e cyclic base >>= C.directAttach h p.nym)

theorem direct_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    C.directPlay e w nonce digest cyclic h =ᵈ
      C.directSim e cyclic base h (C.visible w nonce digest) := by
  have displayLaw : C.directPlay e w nonce digest cyclic h =
      Option.map (C.display e) <$> (C.directTapes h >>= C.freshAt w nonce digest cyclic) := by
    rw [directPlay,map_bind]
    congr 1
    funext u
    simp only [fresh,freshAt,map_bind,map_pure]
    congr 1
    funext a
    congr 1
    funext b
    congr 1
    funext c
    split
    · exact congrArg (fun q => (pure (some
        (A u cyclic (words a b c),q)) : ProbComp (Option V)))
        (funext fun i => (C.readback e w nonce digest u cyclic ok (words a b c) i).symm)
    · rfl
  rw [displayLaw]
  have two := C.toConfig.packet_simulation e cyclic base w nonce digest gen ok.pair
  refine (EvalDistEq.trans ?_ (two.bind_left (C.directAttach h (C.nym w)))).map (Option.map (C.display e))
  simp only [directTapes,freshAt,PSDate.Config.freshPacket,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun b => C.direct_attach_law e w nonce digest cyclic h ok t a b

variable [DecidableEq (Address GT L N D)]

noncomputable def direct (start : Cache₃) : ProbComp Trial :=
  C.directTapes h >>= C.readPacket e w nonce digest cyclic start

theorem perfect (ok : C.Valid e w) (start : Cache₃) :
    Pr{let z ← C.direct e w nonce digest cyclic h start}[C.Success e z] = 1 := by
  rw [prEvent_eq_one_iff]
  intro z hz
  rw [direct,mem_support_bind_iff] at hz
  obtain ⟨t,ht,out⟩ := hz
  exact (C.succeeds_iff e w nonce digest cyclic start ok t out).mpr (C.direct_support h ok.op ht)

theorem direct_empty (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    C.direct e w nonce digest cyclic h (fun _ => none) =ᵈ
      completeView (fun _ => none) <$>
        C.directSim e cyclic base h (C.visible w nonce digest) := by
  refine EvalDistEq.trans ?_ ((C.direct_privacy e w nonce digest cyclic base h gen ok).map _)
  rw [direct,directPlay,map_bind]
  exact EvalDistEq.bind_right _ fun t =>
    C.readPacket_fresh e w nonce digest cyclic (fun _ => none) t (fun _ => rfl)

end Config

end DeviceBinding.PSDatePm
