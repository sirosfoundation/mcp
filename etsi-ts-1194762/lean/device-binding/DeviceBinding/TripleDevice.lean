-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnBoth
import DeviceBinding.PSFourOwnRetry
import DeviceBinding.PSFourTypedSupplied

/-! # Register the native device under the actual PS issuer

Use the PS-only six-coordinate profile, which has disjoint DATE,
polynomial and device positions. Keep the existing schema, append all
seven ordered compressed public key points to the typed context and
recompute the raw device message. No BBS envelope is parsed as PS.
Distinct issuer keys give distinct messages even for arbitrary
commitments, Tom points, nonces and salts. No digest property is used. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot
open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open Six (Provision request domain registered)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

abbrev Issuer := PS.Public BlsG2 6

def context (pk : Issuer) := domain ++ (pk.1 :: List.ofFn pk.2).flatMap issuerKey

theorem words_injective : Function.Injective (List.flatMap issuerKey) := by
  intro l
  induction l with
  | nil =>
    intro r eq
    have size := congrArg List.length eq
    rw [flatMap_fixedLength issuerKey issuerKey_length,
      flatMap_fixedLength issuerKey issuerKey_length] at size
    simp at size
    exact size.symm
  | cons a l ih =>
    intro r eq
    cases r with
    | nil =>
      have size := congrArg List.length eq
      rw [flatMap_fixedLength issuerKey issuerKey_length,
        flatMap_fixedLength issuerKey issuerKey_length] at size
      simp only [List.length_cons,List.length_nil] at size
      omega
    | cons b r =>
      simp only [List.flatMap_cons] at eq
      have head := congrArg (List.take 96) eq
      have ha (x : BlsG2) (t : Octets) : (issuerKey x ++ t).take 96 = issuerKey x := by
        rw [← issuerKey_length x,List.take_left]
      rw [ha,ha] at head
      have e : a = b := by
        apply Subtype.ext
        apply encodeBlsG2Point_injective
        simpa only [issuerKey,bytes_octets] using congrArg bytes head
      subst b
      exact congrArg (List.cons a) (ih (List.append_cancel_left eq))

theorem context_injective : Function.Injective context := by
  intro a b eq
  have E := List.cons.inj (words_injective (List.append_cancel_left eq))
  exact Prod.ext E.1 (List.ofFn_injective E.2)

variable (pk : Issuer)

theorem width : (context pk).length = domain.length + 7 * 96 := by
  unfold context
  rw [List.length_append,flatMap_fixedLength issuerKey issuerKey_length,
    List.length_cons,List.length_ofFn]

theorem fits : Fits request (context pk) := by
  refine ⟨Six.fits.index,?_⟩
  rw [header,List.length_append,width]
  decide

theorem cross_read {other : Issuer} (diff : pk ≠ other)
    (points : Fin 6 → BlsG1) (T : Fin 4 → TomPoint) (salt : DeviceSignatureSalt)
    (n : PluginNonce) {raw : ByteArray}
    (ok : frameAt request (context pk) points T salt n = some raw) :
    (installed (reps := cfg.reps) request (context other)).decodeMessage raw = none := by
  have size : (header (context other)).length = (header (context pk)).length := by
    simp only [header,List.length_append,width]
  have no : header (context pk) ≠ header (context other) :=
    fun h => diff (context_injective (List.append_cancel_left h))
  unfold frameAt at ok
  have bad : parse (limbs := 4) (N := 6) (context other) raw = none := by
    simp [parse,readMessageFields_frame ok,fields,envelope,size,no]
  simp [DeviceCanonicalCodecs.decodeMessage,installed,codec,bad]

variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request (context pk) pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request (context pk) p.pg 128 32 p.digest n (messages d) r d

noncomputable def setup := configure (context pk) (registered p)

theorem enrolled : Admitted C W :=
  admissible request (context pk) p.pg 128 32 p.digest n (messages d) r d p.cyclic
    (signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d) (messages_limbs d)

theorem installed_key :
    (setup pk p).C.context = context pk ∧
    (setup pk p).C.Ready (rawMessages d) ∧
    (setup pk p).C.date.position = 0 ∧
    (setup pk p).C.pm.positions 0 = 1 ∧
    List.ofFn ((setup pk p).C.pos ∘ (setup pk p).codec.request.corePosition) = [2,3,4,5] ∧
    (setup pk p).C.polynomial (policy.encode ∘ rawMessages d) = p.pm.scopePoint := by
  have ok := Six.ready p d
  exact ⟨rfl,⟨ok.admits,ok.lo,ok.hi,ok.count,ok.op,ok.bp,ok.nz,ok.diff⟩,
    rfl,p.position,by change List.ofFn limb = [2,3,4,5]; decide,Six.nym p d⟩

end DeviceBinding.PSFour.Typed.ByIssuer
