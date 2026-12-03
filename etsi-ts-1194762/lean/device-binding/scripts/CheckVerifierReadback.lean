-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedWireAuthentication

open DeviceBinding DeviceBinding.AcceptedTranscript

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def encoding (width : Nat) (word : ByteArray) : Option ByteArray :=
  if word.size = width then some word else none

private def checkFixture (root : System.FilePath) : IO Unit := do
  let message ← IO.FS.readBinFile (root / "device-message.bin")
  let nonce ← IO.FS.readBinFile (root / "nonce.bin")
  let proof ← IO.FS.readBinFile (root / "device-proof.bin")
  let ctx ← IO.FS.readBinFile (root / "device-context.bin")
  let pk ← IO.FS.readBinFile (root / "issuer-pk.bin")
  let header ← IO.FS.readBinFile (root / "credential-header.bin")
  let disclosed ← IO.FS.readBinFile (root / "credential-disclosed.bin")
  let points ← IO.FS.readBinFile (root / "device-commitments.bin")
  let cfg : TransferConfig := ⟨64, 1, 128, 16⟩
  let signed (j : Fin 8) : Fin 11 := ⟨j.val + 3, by omega⟩
  let some layout := requestLayout signed signed |
    throw (IO.userError "failed to construct fixture layout")
  let request : RegisteredRequest 8 8 11 :=
    ⟨0, 0, "device_key".toUTF8, deviceParamsBytes .sharedBit cfg, ⟨64, .inl rfl, by decide⟩, layout⟩
  let some (statement, _, _) := retainEPH cfg request nonce (encoding 48) (encoding 33) message proof |
    throw (IO.userError "fixture did not produce the typed retained statement")
  let some fields := readMessageFields statement.val |
    throw (IO.userError "retained statement fields failed to parse")
  let some outer := readEnvelope fields.env | throw (IO.userError "fixture envelope failed to parse")
  let some selected := readSelectedCredential request.credentialIndex fields.env |
    throw (IO.userError "fixture credential failed to parse")
  let some core := readCredential request.credentialIndex fields.env |
    throw (IO.userError "existing credential reader rejected fixture")
  require (outer.credentials.length == 1 && bytes selected.context == ctx &&
    bytes selected.credential.issuerPk == pk && bytes selected.credential.header == header &&
    bytes selected.credential.disclosed == disclosed) "fixture selected public fields differ from pinned inputs"
  require (bytes core.points == points && core.points == selected.credential.core.points &&
    core.schemaWidth == 11 && core.schemaWidth == selected.credential.core.schemaWidth &&
    core.committed == [0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10] &&
    core.committed == selected.credential.core.committed) "fixture existing core projection changed"
  require (frameCredential selected.credential == outer.credentials.head! &&
    frameEnvelope outer == fields.env) "fixture framing does not round-trip exact bytes"
  let differentCtx : ByteArray := ⟨ctx.data.set! 0 (ctx.data[0]! + 1)⟩
  let differentPk : ByteArray := ⟨pk.data.set! 0 (pk.data[0]! + 1)⟩
  require (checkCredentialScope request.credentialIndex ctx pk statement.val &&
    !(checkCredentialScope request.credentialIndex differentCtx pk statement.val) &&
    !(checkCredentialScope request.credentialIndex ctx differentPk statement.val) &&
    !(checkCredentialScope 1 ctx pk statement.val))
    "scope check accepted altered context, issuer key, or credential selector"
  IO.println s!"fixture retained readback: verified ctx ({ctx.size}), issuer_pk ({pk.size}), header ({header.size}), disclosed ({disclosed.size}) and unchanged 8 × 48-byte D; original framing reproduced exactly"
  IO.println "fixture scope check: accepted expected context and issuer_pk, rejected a one-byte change in either and rejected the absent credential selector"

private def checkControls : IO Unit := do
  let c₀ : CredentialReadback := ⟨[1], [2], [3], ⟨11, [0,3], [4]⟩⟩
  let c₁ : CredentialReadback := ⟨[5, 6], [7, 8], [9, 10], ⟨12, [0,4], [11]⟩⟩
  -- The context contains a whole credential frame as opaque bytes. Selection
  -- must still use the outer credential list and the requested index.
  let ctx := [99, 0] ++ frameCredential c₁
  let outer : EnvelopeReadback := ⟨ctx, [frameCredential c₀, frameCredential c₁]⟩
  let framed := frameEnvelope outer
  for (k, expected) in [(0, c₀), (1, c₁)] do
    let some r := readSelectedCredential k framed |
      throw (IO.userError s!"valid two-credential entry {k} failed")
    require (r.context == ctx && r.credential.issuerPk == expected.issuerPk &&
      r.credential.header == expected.header && r.credential.disclosed == expected.disclosed &&
      r.credential.core.schemaWidth == expected.core.schemaWidth &&
      r.credential.core.committed == expected.core.committed &&
      r.credential.core.points == expected.core.points) s!"two-credential selector read wrong entry {k}"
  require (readSelectedCredential 2 framed).isNone "out-of-range selector accepted"
  require (readSelectedCredential 0 (framed.take (framed.length - 1))).isNone "truncation accepted"
  require (readSelectedCredential 0 (framed ++ [0])).isNone "trailing envelope byte accepted"
  let badInner := frameEnvelope {outer with credentials := [frameCredential c₀, frameCredential c₁ ++ [0]]}
  require ((readSelectedCredential 0 badInner).isSome && (readSelectedCredential 1 badInner).isNone)
    "malformed selected inner credential accepted or changed unselected-entry behavior"
  IO.println "controls: two credential selectors returned their own fields, rejected out-of-range and malformed framing, and ignored the credential-shaped context bytes"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "usage: CheckVerifierReadback.lean FIXTURE_BINARY_DIRECTORY")
  checkFixture (System.FilePath.mk root)
  checkControls
