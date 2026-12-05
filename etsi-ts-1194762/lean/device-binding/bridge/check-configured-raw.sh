#!/usr/bin/env bash
# Copyright (c) 2026 The SIROS Foundation
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

bridge_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
circuit_pkg=$(cd -- "$bridge_dir/.." && pwd)
auth_commit=06260f86cbd0fcc707764ca5dfb1b5f7805c532e
recovery_commit=7376ec527204fbba847f06d3af89fc4eb1f9362f
circuit_commit=41c4e53b4ea1eca4538f15029259dd4fffe251cc

if [[ $# != 2 ]]; then
  printf 'Usage: %s AUTH_CHECKOUT OUTPUT_DIRECTORY\n' "$0" >&2
  exit 2
fi
auth_root=$(cd -- "$1" && pwd)
auth_pkg="$auth_root/etsi-ts-1194762/lean/device-binding"
mkdir -p -- "$2"
out=$(cd -- "$2" && pwd)

if [[ $(git -C "$auth_root" rev-parse HEAD) != "$auth_commit" ]]; then
  printf 'The auth checkout must be at %s.\n' "$auth_commit" >&2
  exit 1
fi
git -C "$auth_root" merge-base --is-ancestor "$recovery_commit" "$auth_commit"
git -C "$circuit_pkg" merge-base --is-ancestor "$circuit_commit" HEAD
printf 'Auth pin %s, recovery ancestor %s, circuit source %s\n' \
  "$auth_commit" "$recovery_commit" "$(git -C "$circuit_pkg" rev-parse HEAD)"

auth_path=${AUTH_LEAN_PATH:-$(cd -- "$auth_pkg" && lake env printenv LEAN_PATH)}
circuit_path=${CIRCUIT_LEAN_PATH:-$(cd -- "$circuit_pkg" && lake env printenv LEAN_PATH)}
module_union=$(mktemp -d "$out/configured-auth-XXXXXX")
trap 'rm -rf -- "$module_union"' EXIT

# Lean resolves one directory for each module prefix. Merge the two checked
# sets of DeviceBinding artifacts, preferring the auth artifact for a shared
# module and retaining the circuit-only byte readers and issuer adapter.
python3 - "$module_union" "$auth_path" "$circuit_path" <<'PYTHON'
import os
from pathlib import Path
import sys

out = Path(sys.argv[1]) / "DeviceBinding"
out.mkdir()
for path in (*sys.argv[2].split(os.pathsep), *sys.argv[3].split(os.pathsep)):
    if not path:
        continue
    root = Path(path) / "DeviceBinding"
    if not root.is_dir():
        continue
    for artifact in root.rglob("*"):
        if artifact.is_file():
            target = out / artifact.relative_to(root)
            if not target.is_file():
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(artifact.resolve())
for module in ("ConfiguredBbsIssuer", "RawOutputReaderDomain", "LazyEnrolledAuthentication", "EnrolledPublicAuthentication", "RegisteredRecoveryGames", "SelectedEnrolledAuthentication", "EnrolledSourceEvent", "EnrolledReadVerifier", "RegisteredVerifierReads", "DomainSetupBudget", "RandomEnrollmentRead", "RandomProvisionedAuthentication", "DisclosurePublicationAuthentication", "RegisteredSchemaAuthentication", "RegisteredSchemaAverage", "VerifierReadTrace"):
    if not (out / f"{module}.olean").is_file():
        raise SystemExit(f"Build both input packages before checking the bridge. Missing {module}.olean.")
PYTHON

export LEAN_PATH="$module_union:$auth_path:$circuit_path"
cd -- "$circuit_pkg"
for module in AcceptedTranscript AcceptedWireResponse RawOutputReaderDomain FullEnvelopeFraming \
  SocketBbsChallenge BbsWireCanonical BbsWireShape BbsWireOperands BbsWireCheck \
  FullEnvelopeSelected FullEnvelopeSourceRows BbsSourceWords PublicXmdWireEncoding RegisteredSchemaXmd BbsSourceChecks \
  EphPreparedTransport P256SourceScaleTransport KestrelShortAffine P256SourceAffineTransport SourceEphAttachment \
  SourceEphEquationCalls FixedEphSource TomSourceArithmetic TomSourceReadback FixedBbsSource RegisteredCurveSuite SourceEphTransferOperands OriginalLimbCommitments RegisteredLimbRead RegisteredSchemaRequest \
  RegisteredSchemaRequestLengths RegisteredParserContext PhysicalEphRead; do
  for artifact in "$module_union/DeviceBinding/$module".*; do
    if [[ -L "$artifact" ]]; then
      unlink "$artifact"
    fi
  done
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$module_union/DeviceBinding/$module.olean" "DeviceBinding/$module.lean"
done
cd -- "$bridge_dir"
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/NativeObservedChallengeRows.olean" NativeObservedChallengeRows.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/RegisteredSchemaRouter.olean" RegisteredSchemaRouter.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/ConfiguredRawAuthentication.olean" ConfiguredRawAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/SelectedPhysicalAcceptance.olean" SelectedPhysicalAcceptance.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/LazyConfiguredAuthentication.olean" LazyConfiguredAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/PaddedSelectedVerifier.olean" PaddedSelectedVerifier.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/MatchedSelectedAuthentication.olean" MatchedSelectedAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/SourceSelectedAuthentication.olean" SourceSelectedAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/ReadOnlySourceAuthentication.olean" ReadOnlySourceAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/ConcreteSelectedReadVerifier.olean" ConcreteSelectedReadVerifier.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/RandomConfiguredReadAuthentication.olean" RandomConfiguredReadAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/RetainedSourceReadAuthentication.olean" RetainedSourceReadAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/ProvisionedRetainedSourceRead.olean" ProvisionedRetainedSourceRead.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedDisclosureReader.olean" DecoratedDisclosureReader.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedDisclosurePort.olean" DecoratedDisclosurePort.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedSelectedRead.olean" DecoratedSelectedRead.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedProvisionedAuthentication.olean" DecoratedProvisionedAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedSourceAuthentication.olean" DecoratedSourceAuthentication.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedRegisteredSources.olean" DecoratedRegisteredSources.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$module_union/DecoratedAcceptedOperands.olean" DecoratedAcceptedOperands.lean
for module in DecoratedFullEnvelopeSource DecoratedObservedBbs DecoratedPreparedSource DecoratedPreparedAuthentication; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$module_union/$module.olean" "$module.lean"
done
for module in RawSourcePublication RawPreparedAuthentication; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$module_union/$module.olean" "$module.lean"
done
for module in AcceptedFullSourceRows AcceptedSourceObserver AcceptedSourceInput AcceptedBbsProjection AcceptedFullOperands; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$module_union/$module.olean" "$module.lean"
done
for module in OriginalSourceSelection OriginalSourceProjection OriginalEphExport OriginalEphPhysical OriginalAcceptedSource OriginalRegisteredCurves RegisteredBbsSourceColumns RegisteredFullCredentialRows RegisteredJointColumns OriginalRawSourceAuthentication RegisteredSchemaRouter RegisteredSchemaApplication \
  RegisteredSchemaFixedKey SchemaSeedRegistration OriginalAcceptedSourceRead SchemaSeededSourceAuthentication SchemaPublicSourceAuthentication \
  SchemaPublicFixedDeployment SchemaFixedRawFamily SameRunRawReadInclusion OriginalSourceReadInclusion OriginalWireVetoReader \
  OriginalAcceptedSourceTrace OperationalPublicReader OperationalSourceXmd OperationalCredentialReads OperationalFullSourceReader OriginalAcl2Target OriginalAcl2Bbs OriginalAcl2EphRows StagedSourceAuthentication ConfiguredStagedSourceReader RegisteredStagedSourceAuthentication; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$module_union/$module.olean" "$module.lean"
done
printf '%s\n' "$LEAN_PATH" > "$out/lean-path"
trap - EXIT
printf 'Checked overlay: %s\n' "$module_union/ConfiguredRawAuthentication.olean"
