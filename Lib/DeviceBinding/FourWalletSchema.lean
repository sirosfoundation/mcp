-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9SchemaReadback
import DeviceBinding.G1WalletCompleteness

/-! A.7.1 registration for one DATE, a one-coefficient polynomial pseudonym
and a device key with two 128-bit limbs per coordinate. All six messages
are hidden and committed. See also acl2/a7/socket/four-registration.lisp. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet
open G9 G2 G1 Socket

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def str (s : String) : Octets := octets s.toUTF8
private def label (s : String) : Octets := frameUint 1 (str s).length ++ str s

/-- Scalar attributes with blind = 0 in A.7.1.4 order. -/
private def attr (name kind : String) (n bits : Nat) : Octets :=
  label name ++ [1] ++ label kind ++ frameUint 2 n ++ frameUint 2 bits ++ [0]

def encodedSchema : Octets :=
  label "pid-four-v1" ++ [3] ++
    attr "birth_date" "date-packed" 1 17 ++
    attr "nym_seed" "nym-seed.issuer-known" 1 255 ++
    attr "device_key" "p256-point-xy.ecdsa-sha256" 4 128

def dateParams : Octets := [2] ++ frameUint 4 20080101
def nymParams : Octets := label "known-offender-matching-ssc" ++ label "verifier.example"
def deviceParams : Octets :=
  [1] ++ label "draft00-shared-bit" ++ [2] ++ frameUint 2 112 ++ frameUint 2 8

/-- Independent literal target shared with the ACL2 encoding theorem. -/
theorem schema_bytes :
    encodedSchema = [11,112,105,100,45,102,111,117,114,45,118,49,3,10,98,105,114,116,104,95,100,97,116,101,1,11,100,97,116,101,45,112,97,99,107,101,100,0,1,0,17,0,8,110,121,109,95,115,101,101,100,1,21,110,121,109,45,115,101,101,100,46,105,115,115,117,101,114,45,107,110,111,119,110,0,1,0,255,0,10,100,101,118,105,99,101,95,107,101,121,1,26,112,50,53,54,45,112,111,105,110,116,45,120,121,46,101,99,100,115,97,45,115,104,97,50,53,54,0,4,0,128,0] ∧
    dateParams = [2,1,50,101,229] ∧
    nymParams = [27,107,110,111,119,110,45,111,102,102,101,110,100,101,114,45,109,97,116,99,104,105,110,103,45,115,115,99,16,118,101,114,105,102,105,101,114,46,101,120,97,109,112,108,101] ∧
    deviceParams = [1,18,100,114,97,102,116,48,48,45,115,104,97,114,101,100,45,98,105,116,2,0,112,0,8] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem schema_width :
    encodedSchema.length = 123 ∧ encodedSchema.getLast? = some 0 ∧
    (frameCredentialHeader 6 encodedSchema).length = 285 := by
  rw [frameCredentialHeader_length]
  decide

def cfg : TransferConfig := ⟨128, 2, 112, 8⟩
theorem validTransfer : cfg.Valid := by constructor <;> decide

def limb (j : Fin 4) : Fin 6 := j.succ.succ

def layout : RegisteredRequest 4 6 6 where
  pluginIndex := 2
  credentialIndex := 0
  attributeName := "device_key".toUTF8
  params := bytes deviceParams
  deviceAttribute := ⟨128, Or.inr (Or.inr rfl), rfl⟩
  layout := ⟨id, limb, limb, fun _ => rfl⟩

def date : DateRangePortConfig 6 where
  context := ⟨0, ⟨str "birth_date", by decide⟩, ⟨dateParams, by decide⟩⟩
  position := 0
  lo := 0
  hi := 40176
  interval := by decide
  bounds := by decide

def seedContext : ScalarPluginContext :=
  ⟨1, ⟨str "nym_seed", by decide⟩, ⟨nymParams, by decide⟩⟩

def entries : List AnnexPluginEntry :=
  [⟨str "date-range/1", 0, str "birth_date", dateParams⟩,
   ⟨str "pseudonym/1", 0, str "nym_seed", nymParams⟩,
   ⟨str "ecdsa-pop/1", 0, str "device_key", deviceParams⟩]

/-- Enroll a public key and fix only the nonce length, leaving the fresh
nonce contents and the hash function free. -/
def request (key : Octets) (nonce : ByteArray) (digest : ByteArray → BindingDigest) :
    AnnexPresentationRequest :=
  ⟨str "verifier.example", nonce, [⟨key, SharedShaReplay.schemaReplyBytes digest encodedSchema, []⟩], entries⟩

theorem widthChecks (key : Octets) (nonce : ByteArray) (digest : ByteArray → BindingDigest)
    (keyWidth : key.length = 96) (nonceWidth : nonce.size = 32) :
    (request key nonce digest).checkWidths = true := by
  have fields : entries.all (fun p => decide (1 ≤ p.id.length ∧ p.id.length ≤ 64 ∧
      p.credential < 1 ∧ p.attributeName.length ≤ 64 ∧ p.params.length ≤ 1024)) = true := by decide
  have h : (str "verifier.example").length ≤ 1024 := by decide
  have n : entries.length = 3 := rfl
  refine Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨?_, fields⟩⟩
  · apply decide_eq_true
    simp only [request, nonceWidth, List.length_cons, List.length_nil, h, n]
    decide
  · simp [request, keyWidth, SharedShaReplay.schemaReplyBytes_length]

theorem request_names (key : Octets) (nonce : ByteArray) (digest : ByteArray → BindingDigest) :
    NamesSchema (request key nonce digest) encodedSchema digest := by
  unfold NamesSchema request
  generalize SharedShaReplay.schemaReplyBytes digest encodedSchema = name
  rfl

end DeviceBinding.AcceptedTranscript.FourWallet
