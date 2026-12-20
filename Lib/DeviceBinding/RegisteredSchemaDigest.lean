-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedTranscript
import DeviceBinding.SharedShaReplayAddresses

/-! Schema naming shared by the four-entry reader and public SHA registration. -/

namespace DeviceBinding.SharedShaReplay

open AcceptedTranscript

/-- The registered A.7.1.4 schema digest's original SHA transcript, with
its canonical schema encoding as the final field. -/
def registeredSchemaAddress (schema : Octets) : ByteArray :=
  frame "ETSI-TS-119-476-2/BBS-CD/1/schema".toUTF8 [("schema", bytes schema)]

/-- Name the selected issuer schema by the response on the actual public SHA
    table. The octets are big-endian, as in the direct SHA interface. -/
def schemaReplyBytes (sha : ByteArray → BindingDigest) (schema : Octets) : Octets :=
  octets (be 32 (sha (registeredSchemaAddress schema)).val)

theorem schemaReplyBytes_length (sha : ByteArray → BindingDigest) (schema : Octets) :
    (schemaReplyBytes sha schema).length = 32 := by
  change (be 32 (sha (registeredSchemaAddress schema)).val).data.toList.length = 32
  rw [Array.length_toList]
  exact be_size 32 (sha (registeredSchemaAddress schema)).val

end DeviceBinding.SharedShaReplay
