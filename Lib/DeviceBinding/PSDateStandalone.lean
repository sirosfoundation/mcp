-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateDirectCache
import DeviceBinding.DateRecord
import DeviceBinding.FourWalletIssuer

/-! # A two-message PS application with one DATE proof

Expose index 0 and commit to the scalar at index 1. The native DATE
verifier checks a numeric range. The two examples differ at that
index. Their context includes all three points of the sampled PS key.
The public digest is recomputed by the honest wallet. An adversarial
application can require the same computation as an extra public test.
No byte-level credential or calendar parser is claimed. -/

namespace DeviceBinding.PSDate.Standalone

open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal
open AcceptedTranscript.FourWallet (issuerKey issuerKey_length)
open DateComparison

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

abbrev Challenge := Fin (2 ^ 256)
abbrev Key := PS.Public BlsG2 2

def pack (n : Challenge) : PluginNonce :=
  ⟨frameUint 32 n.val,by rw [frameUint_length]; decide⟩

theorem pack_injective : Function.Injective (fun n => (pack n).val) := by
  intro i j eq
  apply Fin.ext
  exact (unsigned_frameUint 32 i.val i.isLt).symm.trans
    ((congrArg unsigned eq).trans (unsigned_frameUint 32 j.val j.isLt))

def context (pk : Key) : Octets :=
  octets "PS/DATE/two".toUTF8 ++ (issuerKey pk.1 ++ (issuerKey (pk.2 0) ++ issuerKey (pk.2 1)))

private theorem key_injective : Function.Injective issuerKey := by
  intro a b eq
  apply Subtype.ext
  apply encodeBlsG2Point_injective
  simpa only [issuerKey,bytes_octets] using congrArg bytes eq

theorem context_injective : Function.Injective context := by
  intro p q eq
  unfold context at eq
  obtain ⟨a,r⟩ := List.append_inj (List.append_cancel_left eq)
    (by rw [issuerKey_length,issuerKey_length])
  obtain ⟨b,c⟩ := List.append_inj r (by rw [issuerKey_length,issuerKey_length])
  refine Prod.ext (key_injective a) (funext fun j => ?_)
  fin_cases j
  · exact key_injective b
  · exact key_injective c

def recipe (h : ByteArray → BindingDigest) : Config.Recipe 2 1 :=
  fun _ ctx n v => h (bytes (framePresentationHeader n.val ctx ++ serializeG1 (v 0)))

def date : DateRangePortConfig 1 where
  context := ⟨0,⟨octets "birth_date".toUTF8,by decide⟩,⟨[2] ++ frameUint 4 20080101,by decide⟩⟩
  position := 0
  lo := 0
  hi := 40176
  interval := by decide
  bounds := by decide

def values (b : Bool) : Fin 2 → BLSScalar := ![7,if b then 12001 else 15001]

variable (pg : PedGens BlsG1) (g : BlsG2)

def config : Config 2 1 1 BLSScalar where
  pg := pg
  base := g
  context := []
  pos := fun _ => 1
  unique := by decide
  rev := fun _ => 0
  distinct := by decide
  disjoint := by change [(0 : Fin 2)].Disjoint [1]; simp
  date := date
  encode := id
  admits := fun M => (M 1).val < 2 ^ 17

local notation "C" => config pg g

theorem admission (b : Bool) :
    (C).admits (values b) ∧ (C).date.lo ≤ ((C).encode (values b ((C).pos (C).date.position))).val ∧
    ((C).encode (values b ((C).pos (C).date.position))).val ≤ (C).date.hi := by
  change (values b 1).val < 2 ^ 17 ∧ 0 ≤ (values b 1).val ∧ (values b 1).val ≤ 40176
  cases b <;> decide

theorem different : values false 1 ≠ values true 1 ∧ values false 0 = values true 0 := by
  decide

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT 2 1 1)]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0})
  (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
  (h : ByteArray → BindingDigest)
  (b : Bool) (t : (config pg g).Tape)

local notation "X" => ByIssuer.pair C context e
local notation "J" => Config.signer C e base
local notation "R" => ByIssuer.slot C context e
local notation "A" => ByIssuer.client C context e cyclic (values b) pack (recipe h) t

/-- All two-phase clients with the indicated query bounds. The contract
retains the original law, signed vector, DATE evidence and resource bounds.
The conclusions include the original-game bound for any extra public test. -/
theorem recovery
    (adv : UnfAdv (Address GT 2 1 1) FieldWord BlsG1 BlsG1 BLSScalar Challenge
      (BbsDate.Decorated (Packet 2 1 1 BLSScalar)) Key 2)
    (q₁ q₂ s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (adv.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (adv.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (adv.phase2 st n) (· matches .inr _) q₂) :
    (R).Contract J adv q₁ q₂ s (Config.binds (fun n => (pack n).val)) :=
  (R).contract J adv q₁ q₂ s _
    (ByIssuer.recovery C context e _ base adv q₁ q₂ s pack_injective hs
      (fun pk => (isQueryBoundP_congr_pred fun q => by rcases q with (_ | _) | _ <;> rfl).mp (hq₁ pk))
      (fun w n => (isQueryBoundP_congr_pred fun q => by cases q <;> rfl).mp (hq₂ w n))) hs

/-- One successful signing call, a fresh nonce and two actual queries
for every fixed prover tape. The retained failure estimate still pays
the reduction terms. -/
theorem live :
    Pr{let z ← (X).onlineOriginal J A}[
      (X).Accepted (Config.binds (fun i => (pack i).val)) z ∧
      z.2.1 = [values b] ∧ z.2.2.2.1.1.digest =
        recipe h (PS.publicKey g z.1) (context (PS.publicKey g z.1))
          (pack z.2.2.1) z.2.2.2.1.1.commitments] = 1 ∧
    Pr{let z ← (X).onlineRetained J A 2}[
      ¬ (R).IssuedDate z.1 ∨ z.1.1.2.1 ≠ [values b] ∨
      z.1.1.2.2.2.1.1.digest ≠
        recipe h (PS.publicKey g z.1.1.1) (context (PS.publicKey g z.1.1.1))
          (pack z.1.1.2.2.1) z.1.1.2.2.2.1.1.commitments] ≤
      (4 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A 2 ∧
    expRuns ((X).onlineRetained J A 2) ≤ 5 := by
  obtain ⟨adm,lo,hi⟩ := admission pg g b
  exact ⟨ByIssuer.actual C context e base cyclic (values b) pack (recipe h) t adm lo hi,
    ByIssuer.retained C context e base cyclic (values b) pack (recipe h) t adm lo hi pack_injective⟩

variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
include gen

theorem exact_view :
    ByIssuer.observed C context e base cyclic (values b) pack (recipe h) =ᵈ
      ByIssuer.simulator C context e base cyclic pack (recipe h) (fun _ => 7) := by
  obtain ⟨adm,lo,hi⟩ := admission pg g b
  exact ByIssuer.exact_view C context e base cyclic (values b) pack (recipe h) adm lo hi gen

theorem same_observation :
    ByIssuer.observed C context e base cyclic (values false) pack (recipe h) =ᵈ
      ByIssuer.observed C context e base cyclic (values true) pack (recipe h) :=
  (exact_view pg g e base cyclic h false gen).trans (exact_view pg g e base cyclic h true gen).symm

/-- Any finite upper cover of the initial table suffices. The common
model uses the same public disclosure even when it stops on a prior hit. -/
theorem prior (τ : Config.Table GT 2 1 1)
    (old : Finset (Address GT 2 1 1)) (cover : ∀ a, (τ a).isSome → a ∈ old) :
    Session.tv
      (DirectCache.real C context e base cyclic (values b) pack (recipe h) t τ >>=
        DirectCache.verifyAgain C context e)
      (DirectCache.model C context e base cyclic pack (recipe h) τ (fun _ => 7) >>=
        DirectCache.verifyAgain C context e) ≤ (old.card : ℝ≥0∞) / blsOrder := by
  obtain ⟨adm,lo,hi⟩ := admission pg g b
  exact DirectCache.replayPrivacy C context e base cyclic (values b) pack (recipe h) t τ
    adm lo hi gen old (fun _ _ a _ _ hit => cover a hit)

end DeviceBinding.PSDate.Standalone
