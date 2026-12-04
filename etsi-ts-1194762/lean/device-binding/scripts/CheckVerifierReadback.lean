-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedConcreteDeviceCheck
import DeviceBinding.ConfiguredBbsIssuer

open DeviceBinding DeviceBinding.AcceptedTranscript Socket

set_option exponentiation.threshold 1024

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def fixtureConfig : TransferConfig := ⟨64, 1, 128, 16⟩

private def checkDeviceEquations (input : System.FilePath) (request : RegisteredRequest 8 8 11)
    (nonce message proof : ByteArray) (envelope : Octets)
    (retained : (outer : EnvelopeReadback) × ConcreteRetainedEPH fixtureConfig request nonce outer) : IO Unit := do
  -- Fixture input order is message SHA-256, binding SHA-256, transfer prefixes,
  -- on-curve and link XMD words, SHAKE round bits, and the two BLS generators.
  let words ← IO.FS.readBinFile input
  require (words.size == 400) "unexpected fixture hash, challenge and generator byte length"
  let word (start width : Nat) := unsigned (octets (words.extract start (start + width)))
  let messageHash := fun value => if value == message then (word 0 32 : P256Scalar) else 0
  let answer : DeviceAnswer .sharedBit 8 1 128 :=
    ⟨Fin.ofNat _ (word 32 32), ⟨fun j _ => Fin.ofNat _ (word (64 + 16 * j.val) 16),
      Fin.ofNat _ (word 192 48), Fin.ofNat _ (word 240 48),
      fun round => words.data[288 + round.val / 8]!.toNat.testBit (round.val % 8), ()⟩⟩
  let some y₀ := readBlsG1 false (words.extract 304 352) |
    throw (IO.userError "first fixture BLS commitment generator failed to decode")
  let some y₁ := readBlsG1 false (words.extract 352 400) |
    throw (IO.userError "second fixture BLS commitment generator failed to decode")
  let pg : PedGens BlsG1 := ⟨y₀, y₁⟩
  require (checkConcreteEPH messageHash pg answer retained.2.statement retained.2.wire)
    "original fixture did not pass the concrete Lean device equations"
  -- The last byte of the first transfer integer is a response, outside the binding hash.
  let responseOffset := 4 + 32 + 33 + 33 * 8 + 81 + 26 - 1
  let altered : ByteArray := ⟨proof.data.modify responseOffset (· ^^^ 1)⟩
  let some bad := retainConcreteAnnexEnvelope fixtureConfig request nonce envelope altered |
    throw (IO.userError "one-bit response control failed the structural reader before checking equations")
  require (bad.2.statement.val == message &&
    !(checkConcreteEPH messageHash pg answer bad.2.statement bad.2.wire))
    "a one-bit transfer response change passed the concrete Lean device equations"
  IO.println "fixture equations: original EPH proof passed all concrete Lean checks; a structurally valid one-bit transfer response change failed"

private def checkBbsPayloads {request : RegisteredRequest 8 8 11} {nonce input : ByteArray}
    {scope : PresentationScope 11} {disclosureMap : DisclosureScalarMap 11} {envelope : Octets}
    (directory : System.FilePath) (annexRequest : AnnexPresentationRequest)
    (original : RetainedPresentationEPH fixtureConfig request nonce scope disclosureMap envelope input) : IO Unit := do
  let parameters ← IO.FS.readBinFile (directory / "fixture-bbs-parameters.bin")
  let domainPayload ← IO.FS.readBinFile (directory / "fixture-bbs-domain-payload.bin")
  require (parameters.size == 848) "wrong fixture BBS ciphersuite parameter width"
  let some g := readVector (fun word => readBlsG1 false (bytes word)) 48 15 (octets (parameters.extract 0 720)) |
    throw (IO.userError "configured fixture BBS generators did not decode")
  let some bp2 := readBlsIssuerKey (parameters.extract 720 816) |
    throw (IO.userError "configured BBS pairing base did not decode")
  let generators : SigGens BlsG1 11 := ⟨g 0, g 1, fun j => g ⟨j.val + 2, by omega⟩⟩
  let pedersen : PedGens BlsG1 := ⟨g 13, g 14⟩
  let domain := (unsigned (octets (parameters.extract 816 848)) : BLSScalar)
  -- The external fixture hook returns the independent domain only at its exact byte address.
  let hashDomain : BbsHashToScalar := fun dst payload =>
    if dst == bbsDomainDst && bytes payload == domainPayload then some domain else none
  let some prepared := readBbsVerifierInput original generators pedersen hashDomain |
    throw (IO.userError "native BBS preparation did not request the independently framed domain")
  require (prepared.statement.cidx == [3,4,5,6,7,8,9,10] &&
    Agm.Bbs.undisc prepared.statement == [0,1,3,4,5,6,7,8,9,10] &&
    prepared.proof.mhat.length == 10 && prepared.proof.shat.length == 8 &&
    frameUint 32 prepared.proof.c.val == original.credential.bbsProof.drop (original.credential.bbsProof.length - 32))
    "native BBS proof response ordering or original challenge changed"
  let some issuer := readBlsIssuerKey (bytes scope.issuerKey) |
    throw (IO.userError "could not decode the independently configured issuer in the native assembly")
  let assembly : BbsEphRequest 8 8 11 :=
    ⟨fixtureConfig, request, nonce, scope, disclosureMap, generators, pedersen, hashDomain, issuer, by decide⟩
  let some assembled := readBbsEphOutput assembly envelope input |
    throw (IO.userError "original raw presentation did not enter the native BBS and EPH assembly")
  require (assembled.presentation == input && assembled.envelope == envelope &&
    assembled.retained.retained.2.wire.proof == original.retained.2.wire.proof &&
    assembled.retained.retained.2.statement.val == original.retained.2.statement.val &&
    assembled.bbs.proof.c == prepared.proof.c && assembled.bbs.issuer == issuer &&
    (readBbsEphOutput { assembly with issuer := -issuer } envelope input).isNone)
    "native assembly changed the original BBS/EPH input or selected a different configured issuer"
  IO.println "fixture native assembly: original EPH statement and proof, BBS challenge and typed issuer retained; opposite configured issuer rejected"
  let some registered := readRegisteredBbsEphOutput { assembly with nonce := ByteArray.empty }
      annexRequest envelope input |
    throw (IO.userError "the actual Annex request failed registered BBS/EPH readback")
  let setup := registered.1.native.issuerSetup bp2
  let configuredKey := registered.2.configuredPublicKey bp2
  require (configuredKey.point == issuer && configuredKey.wire == scope.issuerKey &&
    configuredKey.domain == domain && setup.domainAt configuredKey.point == some domain)
    "configured issuer model changed the original wire key or its independently calculated domain"
  let changedSchema := { setup with schema := setup.schema ++ [0] }
  let changedGenerators := { setup with generators := { setup.generators with Q1 := g 2 } }
  require ((setup.domainAt (-configuredKey.point)).isNone &&
    (changedSchema.domainAt configuredKey.point).isNone &&
    (changedGenerators.domainAt configuredKey.point).isNone)
    "the fixture domain hook accepted an altered issuer point, schema, or generator"
  IO.println "fixture issuer setup: real wire read supplies the canonical issuer and exact domain. Altered key, schema, and generator miss."
  require (registered.1.native.nonce == nonce && registered.2.envelope == assembled.envelope &&
    registered.2.presentation == input && registered.2.retained.retained.2.statement.val ==
      original.retained.2.statement.val && registered.2.bbs.proof.c == assembled.bbs.proof.c)
    "registered readback changed the original nonce, signed statement or BBS input"
  let replacement (length : Nat) := { annexRequest with nonce := bytes (List.replicate length 0) }
  let absentIndex := { assembly with layout := { request with pluginIndex := annexRequest.plugins.length } }
  let full := { annexRequest with plugins := List.replicate 16 registered.1.entry }
  let crowded := { annexRequest with plugins := List.replicate 17 registered.1.entry }
  require ((registerAnnexRequest assembly (replacement 16)).isSome &&
    (registerAnnexRequest assembly (replacement 64)).isSome &&
    (registerAnnexRequest assembly (replacement 15)).isNone &&
    (registerAnnexRequest assembly (replacement 65)).isNone)
    "registered reader failed a 15/16/64/65-octet nonce-width control"
  require (full.checkWidths && !crowded.checkWidths &&
    (registerAnnexRequest absentIndex annexRequest).isNone &&
    (registerAnnexRequest assembly crowded).isNone)
    "registered reader failed a 16/17-entry limit or missing-selector control"
  let otherNonce := replacement 16
  let some reframed := readRegisteredBbsEphOutput assembly otherNonce envelope input |
    throw (IO.userError "other-nonce readback failed before verification")
  require (reframed.1.native.nonce == otherNonce.nonce &&
    reframed.2.retained.retained.2.wire.proof == registered.2.retained.retained.2.wire.proof &&
    reframed.2.retained.retained.2.statement.val != registered.2.retained.retained.2.statement.val &&
    reframed.2.bbs.challengePayload != registered.2.bbs.challengePayload)
    "changing the public nonce did not independently change both BBS and EPH preimages"
  IO.println "fixture Annex request: limits and selected entry checked; changing the nonce changed both BBS and EPH preimages"
  let portRequest := configuredBbsPortRequest request nonce scope generators pedersen
  let scalarStatement := BbsPortStatement.ofNative 11 8 prepared.statement
  let scalarFirst := bbsPortFirstMsg portRequest scalarStatement prepared.proof
  require (bbsPortPayload portRequest scalarStatement scalarFirst == bytes prepared.challengePayload)
    "the concrete scalar port changed the Annex BBS challenge payload"
  IO.FS.writeBinFile (directory / "lean-bbs-challenge-payload.bin") (bbsPortPayload portRequest scalarStatement scalarFirst)
  IO.FS.writeBinFile (directory / "lean-bbs-pairing-input.bin") (bytes (prepared.pairingOperands bp2))
  -- Flip the low bit of the first hidden response, after the three fixed responses.
  let responseOffset := 18 + 8 + 3 * 48 + 4 * 32 - 1
  let changed : ByteArray := ⟨input.data.modify responseOffset (· ^^^ 1)⟩
  let some mutated := retainPresentationEPH fixtureConfig request nonce scope disclosureMap envelope changed |
    throw (IO.userError "the hidden response control did not retain the unchanged BBS commitments and EPH proof")
  let some bad := readBbsVerifierInput mutated generators pedersen hashDomain |
    throw (IO.userError "the canonical hidden response control did not reach typed BBS verification")
  require (bad.proof.c == prepared.proof.c && bad.pairingOperands bp2 == prepared.pairingOperands bp2 &&
    bad.challengePayload != prepared.challengePayload && mutated.plugin.proof == original.plugin.proof)
    "altering the hidden response did not preserve the pairing and EPH inputs or change the challenge payload"
  IO.FS.writeBinFile (directory / "lean-bbs-altered-payload.bin") (bytes bad.challengePayload)
  IO.println "fixture BBS equations: native proof responses and signed positions reconstructed; scalar port kept the exact hash payload and pairing inputs"

private def checkFixture (root : System.FilePath)
    (acl2Envelope deviceWords rawPresentation bbsDirectory : Option System.FilePath) : IO Unit := do
  let message ← IO.FS.readBinFile (root / "device-message.bin")
  let nonce ← IO.FS.readBinFile (root / "nonce.bin")
  let proof ← IO.FS.readBinFile (root / "device-proof.bin")
  let audience ← IO.FS.readBinFile (root / "request-audience.bin")
  let body ← IO.FS.readBinFile (root / "request-body.bin")
  let ctx ← IO.FS.readBinFile (root / "device-context.bin")
  let pk ← IO.FS.readBinFile (root / "issuer-pk.bin")
  let schema ← IO.FS.readBinFile (root / "issuer-schema.bin")
  let header ← IO.FS.readBinFile (root / "credential-header.bin")
  let disclosed ← IO.FS.readBinFile (root / "credential-disclosed.bin")
  let points ← IO.FS.readBinFile (root / "device-commitments.bin")
  let cfg := fixtureConfig
  let signed (j : Fin 8) : Fin 11 := ⟨j.val + 3, by omega⟩
  let some layout := requestLayout signed signed |
    throw (IO.userError "failed to construct fixture layout")
  let request : RegisteredRequest 8 8 11 :=
    ⟨0, 0, "device_key".toUTF8, deviceParamsBytes .sharedBit cfg, ⟨64, .inl rfl, by decide⟩, layout⟩
  let some (statement, _, _) := retainEPH cfg request nonce (readBlsG1 true) readTomCompressed message proof |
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
  let some typed := readDisclosures 11 selected.credential.disclosed |
    throw (IO.userError "fixture disclosure did not decode as a canonical signed index and scalar")
  let fromBbsInputs := credentialFromBbsInputs (octets pk) (octets schema) typed core.committed core.points
  let expectedScalar := unsigned (octets (disclosed.extract 2 34))
  require (selected.credential.header == frameCredentialHeader 11 (octets schema) &&
    readCredentialHeader selected.credential.header == some (11, octets schema) &&
    (typed.map fun (index, scalar) => (index.val, scalar.val)) == [(2, expectedScalar)] &&
    frameCredential fromBbsInputs == outer.credentials.head!)
    "independent issuer schema or canonical BBS disclosure did not reproduce fixture fields"
  let some publicDisclosures := readDisclosures 11 (octets disclosed) |
    throw (IO.userError "independent fixture disclosures failed to decode")
  let committed := (List.ofFn layout.indexes).flatMap fun index => [0, UInt8.ofNat index.val]
  let canonicalCredential := credentialFromBbsInputs (octets pk) (octets schema) publicDisclosures
    committed (octets points)
  let canonicalEnvelope : EnvelopeReadback :=
    ⟨frameRequestContext (octets audience) (octets body), [frameCredential canonicalCredential]⟩
  let some produced := retainConcreteAnnexEPH cfg request nonce canonicalEnvelope proof |
    throw (IO.userError "constructing the device signing input from verifier data failed")
  require (bytes canonicalEnvelope.context == ctx && produced.statement.val == message &&
    produced.wire.proof == proof && encodeBlsG2Point produced.issuer.val == pk)
    "constructive verifier path did not reproduce the original signed input, proof and issuer key"
  let env ← match acl2Envelope with
    | none => pure fields.env
    | some path => octets <$> IO.FS.readBinFile path
  let some framed := retainConcreteAnnexEnvelope cfg request nonce env proof |
    throw (IO.userError "serialized Annex envelope did not produce a concrete retained proof")
  require (frameEnvelope framed.1 == env && framed.2.statement.val == message &&
    framed.2.wire.proof == proof && encodeBlsG2Point framed.2.issuer.val == pk &&
    (retainConcreteAnnexEnvelope cfg request nonce (env ++ [0]) proof).isNone)
    "serialized Annex envelope did not retain the exact signing input or rejected framing incorrectly"
  if acl2Envelope.isSome then
    IO.println "cross-verifier fixture: ACL2-reconstructed envelope bytes produced the exact original Lean retained statement and EPH proof"
  else
    IO.println "fixture serialized envelope: original bytes and EPH proof read back exactly; trailing bytes rejected"
  if let some path := deviceWords then checkDeviceEquations path request nonce message proof env framed
  if let some path := rawPresentation then
    let presentation ← IO.FS.readBinFile path
    let originalCore ← IO.FS.readBinFile (root / "bbs-core.bin")
    let scope : PresentationScope 11 :=
      ⟨[1], [octets "ecdsa-pop/1".toUTF8], octets ctx, octets pk, octets schema, [2]⟩
    let mapDisclosure : DisclosureScalarMap 11 := fun index raw =>
      if index == 2 && raw == [68, 69] then some (expectedScalar : BLSScalar) else none
    let some bound := retainPresentationEPH cfg request nonce scope mapDisclosure env presentation |
      throw (IO.userError "the original BCDP presentation did not feed the concrete retained verifier")
    require (frameAnnexPresentation bound.presentation == octets presentation &&
      bytes bound.credential.bbsProof == originalCore && bytes bound.plugin.proof == proof &&
      bound.retained.2.wire.proof == proof && bound.retained.2.statement.val == message &&
      bytes bound.selected.credential.core.points == points && encodeBlsG2Point bound.retained.2.issuer.val == pk)
      "original proof bytes or selected credential fields changed through BCDP retention"
    require ((readAnnexPresentation [1] scope.pluginIds (presentation.push 0)).isNone &&
      (readAnnexPresentation [1] scope.pluginIds (presentation.extract 0 (presentation.size - 1))).isNone &&
      (readAnnexPresentation [0] scope.pluginIds presentation).isNone &&
      (readAnnexPresentation [1] [octets "other/1".toUTF8] presentation).isNone)
      "BCDP reader accepted a malformed length, disclosure count or plugin ID"
    let rawCore := octets originalCore
    let zeroResponse := rawCore.take 152 ++ List.replicate 32 0 ++ rawCore.drop 184
    let identityFirst := rawCore.take 8 ++ (192 :: List.replicate 47 0) ++ rawCore.drop 56
    require ((readBbsCommitmentBytes 11 1 8 (rawCore ++ [0])).isNone &&
      (readBbsCommitmentBytes 11 1 8 zeroResponse).isNone &&
      (readBbsCommitmentBytes 11 1 8 identityFirst).isNone)
      "BBS wire reader accepted malformed framing, a zero response or an identity first point"
    let reversedD := (originalCore.extract 0 568) ++ (originalCore.extract 616 664) ++
      (originalCore.extract 568 616) ++ (originalCore.extract 664 originalCore.size)
    let changed := presentation.extract 0 18 ++ reversedD ++ presentation.extract 1258 presentation.size
    let changedKey := { scope with issuerKey := 0 :: scope.issuerKey.drop 1 }
    let wrong (j : Fin 8) : Fin 11 := ⟨if j.val == 0 then 2 else j.val + 3, by split <;> omega⟩
    let some wrongLayout := requestLayout wrong wrong |
      throw (IO.userError "the same-size wrong index control layout did not construct")
    let wrongRequest := { request with layout := wrongLayout }
    require ((readBbsCommitmentBytes 11 1 8 (octets reversedD)).isSome &&
      (retainPresentationEPH cfg request nonce scope mapDisclosure env changed).isNone &&
      (retainPresentationEPH cfg request nonce changedKey mapDisclosure env presentation).isNone &&
      (retainPresentationEPH cfg wrongRequest nonce scope mapDisclosure env presentation).isNone)
      "the concrete reader accepted reordered D, the wrong issuer, or wrong signed positions"
    IO.println "fixture BCDP: original BBS proof and EPH proof selected from untouched presentation; trailing, truncated, reordered D, wrong issuer and wrong index controls rejected"
    if let some directory := bbsDirectory then
      -- One 96-octet issuer key follows the two one-octet counts in this fixture.
      let annexRequest : AnnexPresentationRequest :=
        ⟨octets audience, nonce, [⟨octets pk, octets (body.extract 98 130),
          [octets "nationality".toUTF8]⟩], [⟨octets "ecdsa-pop/1".toUTF8, 0,
          octets request.attributeName, octets request.params⟩]⟩
      require (annexRequest.body == octets body) "typed Annex request did not reproduce the original request body"
      checkBbsPayloads directory annexRequest bound
  let badIssuer := { canonicalCredential with issuerPk := 192 :: List.replicate 95 0 }
  let badEnvelope := { canonicalEnvelope with credentials := [frameCredential badIssuer] }
  require ((retainAnnexEPH cfg request nonce (readBlsG1 true) readTomCompressed badEnvelope proof).isSome &&
    (retainConcreteAnnexEPH cfg request nonce badEnvelope proof).isNone)
    "combined verifier path did not reject an identity key in the selected credential"
  require ((frameDeviceMessage {fields with pluginIndex := 65536}).isNone &&
    (frameDeviceMessage {fields with nh := []}).isNone)
    "device-message producer accepted an oversized plugin index or short holder nonce"
  let differentCtx : ByteArray := ⟨ctx.data.set! 0 (ctx.data[0]! + 1)⟩
  let differentPk : ByteArray := ⟨pk.data.set! 0 (pk.data[0]! + 1)⟩
  require (checkCredentialScope request.credentialIndex ctx pk statement.val &&
    !(checkCredentialScope request.credentialIndex differentCtx pk statement.val) &&
    !(checkCredentialScope request.credentialIndex ctx differentPk statement.val) &&
    !(checkCredentialScope 1 ctx pk statement.val))
    "scope check accepted altered context, issuer key, or credential selector"
  IO.println s!"fixture retained readback: verified ctx ({ctx.size}), issuer_pk ({pk.size}), header ({header.size}), disclosed ({disclosed.size}) and unchanged 8 × 48-byte D; original framing reproduced exactly"
  IO.println "fixture scope check: accepted expected context and issuer_pk, rejected a one-byte change in either and rejected the absent credential selector"
  IO.println "fixture BBS inputs: independently encoded issuer schema reproduced the header; the canonical disclosure was recovered at signed index 2"
  IO.println "fixture producer: independent request bytes, issuer schema, disclosures, BBS commitments, nonce and EPH proof reproduced the exact retained message"
  IO.println "fixture concrete retention: checked EPH kept the original proof and selected G2 issuer key, and rejected an identity issuer key in the same credential"
  let originalTom := proof.extract 69 102
  let badTag : ByteArray := ⟨originalTom.data.set! 0 4⟩
  require ((readTomCompressed originalTom).isSome && (readTomCompressed badTag).isNone &&
    (readTomCompressed (bytes (List.replicate 33 0))).isSome &&
    (readTomCompressed (bytes (List.replicate 32 0))).isNone)
    "Tom-256 point decoder failed the finite point, tag or identity control"
  require (readTomCompressed (encodeTomCompressed tomGT) == some tomGT &&
    readTomCompressed (encodeTomCompressed tomHT) == some tomHT &&
    (2 : TomScalar) • tomGT == tomGT + tomGT)
    "registered Tom-256 generator decoding or concrete scalar action failed"
  IO.println "fixture Tom-256: original compressed points and registered generators decoded; scalar action checked, bad tag and short identity rejected"
  let some issuer := readBlsIssuerKey (bytes selected.credential.issuerPk) |
    throw (IO.userError "retained fixture issuer key rejected by G2 decoder")
  require (encodeBlsG2Point issuer.val == pk)
    "decoded G2 issuer key did not re-encode to the original public key bytes"
  let oppositeKey : ByteArray := ⟨pk.data.modify 0 (· ^^^ 32)⟩
  let some oppositeIssuer := readBlsIssuerKey oppositeKey |
    throw (IO.userError "issuer key with the opposite canonical sign did not decode")
  require (oppositeIssuer == -issuer && oppositeIssuer != issuer)
    "issuer points with identical x and opposite signs did not decode distinctly"
  let bareOnCurveG1 := bytes (128 :: List.replicate 47 0)
  let g1Identity := bytes (192 :: List.replicate 47 0)
  let g2Identity := bytes (192 :: List.replicate 95 0)
  require ((readBlsG1 true g1Identity).isSome && (readBlsG1 false g1Identity).isNone &&
    (readBlsG1 true bareOnCurveG1).isNone && (readBlsIssuerKey g2Identity).isNone &&
    (readBlsIssuerKey (pk.push 0)).isNone)
    "BLS field, subgroup or identity control failed"
  IO.println "fixture BLS12-381: retained G1 commitments and G2 issuer key decoded; on-curve order-three G1 point, G2 identity and trailing byte rejected"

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

private def checkBbsControls : IO Unit := do
  let schema : Octets := [44, 1, 2]
  let header := frameCredentialHeader 11 schema
  require (readCredentialHeader header == some (11, schema) &&
    (readCredentialHeader (header ++ [0])).isNone &&
    (readCredentialHeader (header.take (header.length - 1))).isNone)
    "credential header parser did not consume the exact field framing"
  require (readDisclosures 11 [] == some []) "empty disclosure list was rejected"
  let entries : List (Fin 11 × BLSScalar) := [(0, 0), (2, 1), (10, ((blsOrder - 1 : Nat) : BLSScalar))]
  let encoded := frameDisclosures entries
  require (readDisclosures 11 encoded == some entries) "ascending canonical disclosures were rejected"
  require ((readDisclosures 11 (frameDisclosures entries.reverse)).isNone &&
    (readDisclosures 11 (frameDisclosures (entries ++ [(10, 2)]))).isNone &&
    (readDisclosures 10 encoded).isNone &&
    (readDisclosures 11 (encoded ++ [0])).isNone &&
    (readDisclosures 11 ([0, 2] ++ List.replicate 32 255)).isNone)
    "disclosure parser accepted a bad order, index, length, or scalar"
  IO.println "BBS controls: empty and three ascending disclosures accepted; descending and duplicate indexes, out-of-range indexes, extra bytes and a noncanonical scalar rejected"

def main (args : List String) : IO Unit := do
  match args with
  | [root] => checkFixture (System.FilePath.mk root) none none none none
  | [root, envelope] => checkFixture (System.FilePath.mk root) (some (System.FilePath.mk envelope)) none none none
  | [root, envelope, words] =>
    checkFixture (System.FilePath.mk root) (some (System.FilePath.mk envelope)) (some (System.FilePath.mk words)) none none
  | [root, envelope, "--presentation", presentation] =>
    checkFixture (System.FilePath.mk root) (some (System.FilePath.mk envelope)) none
      (some (System.FilePath.mk presentation)) none
  | [root, envelope, "--presentation", presentation, "--bbs", directory] =>
    checkFixture (System.FilePath.mk root) (some (System.FilePath.mk envelope)) none
      (some (System.FilePath.mk presentation)) (some (System.FilePath.mk directory))
  | _ => throw (IO.userError "usage: CheckVerifierReadback.lean FIXTURE_DIRECTORY [ACL2_ENVELOPE [DEVICE_WORDS | --presentation PRESENTATION [--bbs DIRECTORY]]]")
  checkControls
  checkBbsControls
