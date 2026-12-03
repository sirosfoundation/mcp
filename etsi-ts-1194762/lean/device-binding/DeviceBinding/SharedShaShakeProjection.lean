-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaDirectReader
import DeviceBinding.SharedShaReplayNative
import VCVio.OracleComp.QueryTracking.RandomOracle.Encoded

/-! # The SHAKE prefix in the native device projection -/

namespace DeviceBinding.SharedShaReplay.ShakeProjection

open OracleComp OracleSpec SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

abbrev SMBits := SMRound → Bool
abbrev TypedShake := BindingDigest →ₒ SMBits
abbrev RawShake := Signing.Table.Spec ByteArray Prefix128
abbrev World := unifSpec + (TypedShake + ShakePort)

def address (digest : BindingDigest) : ByteArray :=
  frame (deviceDST "sm-bits") (digestFields digest)

private def decode (key : ByteArray) : Option BindingDigest :=
  match readFrameWords (deviceDST "sm-bits") [("M", 32)] key with
  | [word] => some (digestFromBE word)
  | _ => none

/-- Read the native SHAKE address only after re-encoding all framed bytes. -/
def readAddress (key : ByteArray) : Option BindingDigest := do
  let d ← decode key
  if key = address d then some d else none

private theorem decode_address (d : BindingDigest) : decode (address d) = some d := by
  have hr := readFrameWords_frame (deviceDST "sm-bits") (digestFields d)
  simp only [digestFields, List.map_cons, List.map_nil, be_size] at hr
  unfold decode address digestFields
  rw [hr]
  exact congrArg some (digestFromBE_be d)

theorem readAddress_spec (key : ByteArray) (d : BindingDigest) :
    readAddress key = some d ↔ key = address d := by
  constructor
  · intro h
    unfold readAddress at h
    obtain ⟨d', _, output⟩ := Option.bind_eq_some_iff.mp h
    change (if key = address d' then some d' else none) = some d at output
    split at output
    next equal => exact (Option.some.inj output) ▸ equal
    next => cases output
  · rintro rfl
    simp [readAddress, decode_address]

@[simp] theorem readAddress_address (digest : BindingDigest) : readAddress (address digest) = some digest :=
  (readAddress_spec _ _).mpr rfl

theorem readAddress_none (key : ByteArray) : readAddress key = none ↔ ∀ d, key ≠ address d := by
  cases routed : readAddress key with
  | none =>
      simp only [true_iff]
      intro d eq
      have h := (readAddress_spec _ d).mpr eq
      rw [routed] at h
      cases h
  | some d =>
      simp only [reduceCtorEq, false_iff]
      exact fun outside => outside d ((readAddress_spec _ _).mp routed)

theorem address_injective : Function.Injective address := by
  intro left right same
  exact Option.some.inj ((readAddress_address left).symm.trans
    ((congrArg readAddress same).trans (readAddress_address right)))

def bitsEquiv : Prefix128 ≃ SMBits :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finTwoEquiv)

theorem bitsEquiv_bit (word : Prefix128) (i : SMRound) :
    bitsEquiv word i = decide (word.val / 2 ^ i.val % 2 = 1) := by
  rfl

/-- Native verification retains the little-endian 128-bit SHAKE prefix
at the exact registered `sm-bits` frame, in either profile. -/
theorem projectVerifier_smBit (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps bits : Nat) (fits : bits ≤ 384) (digest : BindingDigest) :
    (projectDeviceTuple profile limbs reps bits fits
      (digest, fixedVerifierWords shaFn shake profile limbs reps digest)).2.smBit = bitsEquiv (shake (address digest)) := by
  funext i
  let word := shake (address digest)
  have native : (projectDeviceTuple profile limbs reps bits fits
      (digest, fixedVerifierWords shaFn shake profile limbs reps digest)).2.smBit i =
      decide ((prefixWord (by decide : 128 ≤ 384) word).val / 2 ^ 256 / 2 ^ i.val % 2 = 1) :=
    smSplit_bit (prefixWord (by decide : 128 ≤ 384) word) i
  have readWord := congrArg Fin.val (prefixWord_read (by decide : 128 ≤ 384) word)
  rw [splitRawWord_prefix_val] at readWord
  change (prefixWord (by decide : 128 ≤ 384) word).val / 2 ^ 256 = word.val at readWord
  rw [native, readWord, bitsEquiv_bit]

/-- The native callback's selected SM bit word comes from this exact SHAKE
request and is padded to the verifier's existing raw tuple representation. -/
theorem derivation_sm {limbs reps : Nat} (digest : BindingDigest) :
    derivation (derivationAddress digest
      (.inr (.inr (.inr (.inl ()))) : DeviceDerivationAddress limbs reps)) =
      prefixWord (by decide : 128 ≤ 384) <$> shake128 (address digest) := rfl

theorem readDeviceAnswer_fixed_smBit (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps bits : Nat) (fits : bits ≤ 384) (key : LogicalDeviceKey) :
    (fun out => out.2.smBit) <$> fixedClient shaFn shake (readDeviceAnswer profile limbs reps bits fits key) =
      pure (bitsEquiv (shake (address (fixedRoot shaFn key)))) := by
  rw [readDeviceAnswer_fixed, map_pure]
  exact congrArg pure (projectVerifier_smBit shaFn shake profile limbs reps bits fits (fixedRoot shaFn key))

noncomputable def encodedShake : RandomOracleEncoding TypedShake ByteArray Prefix128 :=
  RandomOracleEncoding.ofSplit (Tail := fun _ => Unit) address readAddress
    (fun {_ _} h => ((readAddress_spec _ _).mp h).symm) (fun d => by rw [readAddress_address]; rfl)
    (fun _ =>
      { toFun := fun word => (bitsEquiv word, ())
        invFun := fun x => bitsEquiv.symm x.1
        left_inv := fun _ => bitsEquiv.symm_apply_apply _
        right_inv := fun ⟨_, ()⟩ => by simp })

def readPublic (key : ByteArray) : OracleComp World Prefix128 := World.query (.inr (.inr key))

def readNative (digest : BindingDigest) : OracleComp World SMBits := World.query (.inr (.inl digest))

def physicalRead (key : ByteArray) : OracleComp RawShake Prefix128 := RawShake.query (.inr key)

@[simp] theorem encode_public (key : ByteArray) :
    simulateQ encodedShake.encodeImpl (readPublic key) = physicalRead key := rfl

@[simp] theorem encode_native (digest : BindingDigest) :
    simulateQ encodedShake.encodeImpl (readNative digest) = bitsEquiv <$> physicalRead (address digest) := rfl

/-- The two SHAKE interfaces agree in the joint law of any adaptive output
and the completed public prefix table. Public reads are unrestricted. -/
theorem publicShake_lazy {A : Type} (P : OracleComp World A) :
    (simulateQ encodedShake.singleImpl P).run ∅ =ᵈ (do
      let out ← (simulateQ encodedShake.typedImpl P).run (∅, ∅)
      let full ← encodedShake.fill out.2
      pure (out.1, full)) :=
  encodedShake.singleImpl_run_evalDistEq_typedImpl_fill_of_injective address_injective P

/-- If the public SHAKE table already holds this frame's prefix, verification
uses the corresponding native bits without sampling a new answer. -/
theorem nativeRead_cached (digest : BindingDigest) (word : Prefix128) (cache : ShakePort.QueryCache)
    (held : cache (address digest) = some word) :
    (simulateQ encodedShake.singleImpl (readNative digest)).run cache = pure (bitsEquiv word, cache) := by
  rw [← encodedShake.simulateQ_romImpl_simulateQ_encodeImpl, encode_native, simulateQ_map,
    StateT.run_map, physicalRead, simulateQ_spec_query]
  change (fun out => (bitsEquiv out.1, out.2)) <$> (ShakePort.randomOracle (address digest)).run cache = _
  rw [randomOracle.run_eq, held, map_pure]

/-- Whether a public read is fresh or cached, verification at those same
framed bytes uses its exact reply with no further SHAKE sampling. -/
theorem publicRead_nativeReadback (digest : BindingDigest) (cache : ShakePort.QueryCache)
    (out : Prefix128 × ShakePort.QueryCache)
    (hit : out ∈ support ((simulateQ encodedShake.singleImpl (readPublic (address digest))).run cache)) :
    (simulateQ encodedShake.singleImpl (readNative digest)).run out.2 = pure (bitsEquiv out.1, out.2) := by
  apply nativeRead_cached
  rw [← encodedShake.simulateQ_romImpl_simulateQ_encodeImpl, encode_public, physicalRead,
    simulateQ_spec_query] at hit
  change out ∈ support ((ShakePort.randomOracle (address digest)).run cache) at hit
  rw [randomOracle.run_eq] at hit
  cases previous : cache (address digest) with
  | none =>
      rw [previous, mem_support_bind_iff] at hit
      obtain ⟨word, _, recorded⟩ := hit
      rw [support_pure, Set.mem_singleton_iff] at recorded
      subst out
      exact OracleSpec.QueryCache.cacheQuery_self _ _ _
  | some word =>
      rw [previous, support_pure, Set.mem_singleton_iff] at hit
      subst out
      exact previous

abbrev Table := Signing.Table.Cache ByteArray Prefix128

private def pack {A : Type} (out : A × Table) : A × ShakePort.QueryCache :=
  (out.1, ⟨out.2⟩)

private theorem shakeRom_step (t : RawShake.Domain) (cache : Table) :
    pack <$> (Signing.Table.impl (fun _ => $ᵗ Prefix128) t).run cache = (ShakePort.romImpl t).run ⟨cache⟩ := by
  cases t with
  | inl n =>
      change pack <$> ((fun a => (a, cache)) <$> (liftM (unifSpec.query n) : ProbComp _)) = _
      rw [Functor.map_map]
      rfl
  | inr key =>
      change pack <$> (Signing.Table.impl (fun _ => $ᵗ Prefix128) (.inr key)).run cache =
        (ShakePort.randomOracle key).run ⟨cache⟩
      rw [randomOracle.run_eq]
      cases present : cache key with
      | some word => simp [Signing.Table.impl, StateT.run, present, pack]
      | none =>
          simp [Signing.Table.impl, StateT.run, present, pack, map_eq_bind_pure_comp]
          rfl

private theorem shakeRom_run {A : Type} (P : OracleComp RawShake A) (cache : Table) :
    pack <$> (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128)) P).run cache =
      (simulateQ ShakePort.romImpl P).run ⟨cache⟩ := by
  induction P using OracleComp.inductionOn generalizing cache with
  | pure _ => simp [pack]
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at *
      rw [← shakeRom_step, bind_map_left]
      exact bind_congr fun z => ih z.1 z.2

/-- A terminating adaptive client admits a finite presample of its raw
SHAKE addresses. Eager fixed-function and lazy table semantics agree from
any initial cache, which can retain prior public queries. -/
theorem publicShake_eagerLazy {A : Type} (P : OracleComp World A) (initial : Table) :
    ∃ keys : List ByteArray,
      (Signing.Table.prefill (fun _ => $ᵗ Prefix128) keys initial >>= fun cache =>
        simulateQ (Signing.Table.fixed (fun key => (cache key).getD 0))
          (simulateQ encodedShake.encodeImpl P)) =ᵈ
      Prod.fst <$> (simulateQ encodedShake.singleImpl P).run ⟨initial⟩ := by
  let physical := simulateQ encodedShake.encodeImpl P
  obtain ⟨keys, covers⟩ := Signing.Table.finiteKeys physical
  refine ⟨keys, ?_⟩
  have ordinary : (simulateQ encodedShake.singleImpl P).run ⟨initial⟩ =
    pack <$> (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128)) physical).run initial := by
    rw [← encodedShake.simulateQ_romImpl_simulateQ_encodeImpl]
    exact (shakeRom_run physical initial).symm
  rw [ordinary, Functor.map_map]
  exact Signing.Table.fixedTableFrom (fun _ => $ᵗ Prefix128) physical keys 0 initial covers

private theorem nativeRead_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (limbs reps bits : Nat) (fits : bits ≤ 384) (digest : BindingDigest) :
    simulateQ (Signing.Table.fixed shake) (simulateQ encodedShake.encodeImpl (readNative digest)) =
      pure ((projectDeviceTuple profile limbs reps bits fits
        (digest, fixedVerifierWords shaFn shake profile limbs reps digest)).2.smBit) := by
  rw [encode_native, simulateQ_map, physicalRead, simulateQ_spec_query, projectVerifier_smBit]
  rfl

/-- The native bit read follows an arbitrary public or typed SHAKE prefix.
The prefix may adapt its choice of binding digest to every SHAKE answer. -/
def afterPublic {A : Type} (pre : OracleComp World (A × BindingDigest)) : OracleComp World (A × SMBits) := do
  let (observed, digest) ← pre
  let bits ← readNative digest
  pure (observed, bits)

/-- In the actual verifier bit projection, one presampled fixed SHAKE
function and the lazy physical table give the same distribution after an
arbitrary prefix of SHAKE observations. The same presample answers every
prefix request, including requests at the subsequently selected frame. -/
theorem projectedVerifier_eagerLazy {A : Type} (pre : OracleComp World (A × BindingDigest))
    (initial : Table) (shaFn : ByteArray → BindingDigest) (profile : Profile)
    (limbs reps bits : Nat) (fits : bits ≤ 384) :
    ∃ keys : List ByteArray,
      (Signing.Table.prefill (fun _ => $ᵗ Prefix128) keys initial >>= fun cache => do
        let shake := fun key => (cache key).getD 0
        let (seen, d) ← simulateQ (Signing.Table.fixed shake) (simulateQ encodedShake.encodeImpl pre)
        pure (seen, (projectDeviceTuple profile limbs reps bits fits
          (d, fixedVerifierWords shaFn shake profile limbs reps d)).2.smBit)) =ᵈ
      Prod.fst <$> (simulateQ encodedShake.singleImpl (afterPublic pre)).run ⟨initial⟩ := by
  obtain ⟨keys, law⟩ := publicShake_eagerLazy (afterPublic pre) initial
  refine ⟨keys, ?_⟩
  have same (shake : ByteArray → Prefix128) :
      simulateQ (Signing.Table.fixed shake) (simulateQ encodedShake.encodeImpl (afterPublic pre)) = (do
        let (seen, d) ← simulateQ (Signing.Table.fixed shake) (simulateQ encodedShake.encodeImpl pre)
        pure (seen, (projectDeviceTuple profile limbs reps bits fits
          (d, fixedVerifierWords shaFn shake profile limbs reps d)).2.smBit)) := by
    simp only [afterPublic, simulateQ_bind, simulateQ_pure]
    refine bind_congr fun out => ?_
    rcases out with ⟨seen, d⟩
    rw [nativeRead_fixed shaFn shake profile limbs reps bits fits, pure_bind]
  simpa only [same] using law

end DeviceBinding.SharedShaReplay.ShakeProjection
