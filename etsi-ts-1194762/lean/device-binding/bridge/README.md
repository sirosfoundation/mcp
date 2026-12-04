# Configured raw authentication bridge

The overlay pins the configured circuit adapter at `41c4e53` and the auth
package at `5683659`, which includes the registered recovery games at
`7376ec5`. It keeps both package histories and connects their checked Lean
modules through one `ConfiguredRawFamily`.

Build the DeviceBinding package in each exact input checkout with its own
Lean toolchain and Lake dependencies. From the circuit device-binding
directory, run

```sh
bash bridge/check-configured-raw.sh /absolute/path/to/auth-checkout /absolute/path/to/output
```

The check produces a compiled overlay in the output directory and writes its
dependency path to `lean-path`. Set `LEAN_PATH` from that file when invoking
Lean on source that imports `ConfiguredRawAuthentication`. For isolated
builds, `AUTH_LEAN_PATH` and `CIRCUIT_LEAN_PATH` can name the
version-matched compiled package paths. The checker verifies
the auth checkout pin and the circuit adapter ancestry before importing
the artifacts. The caller can run the check under its usual build cap.

The family takes the original registration, an admitted encoding of
each sampled nonce, one genuine successful raw read, the configured
pairing, and the issuer's actual key law and signing operation. The
raw score runs the same registered reader, rejects a failed read, and
scores the successful retained proof with the original physical pass
replies and log. The same family supplies the parsed binding tail and
reader premises to `enrolled_public_full_bound` and `kept_recovery_bound`.
The physical registration equalities preserve the original pass and its log.
Enrollment and the pinned games keep their original definitions.

## ACL2 and the full event

ACL2 supplies `ep-verify-socket-presentation-of-full-acceptance`, which
projects full verification to the selected socket entry on the same bytes.
The Lean selected-pair transfer
`readRegisteredBbsEphOutput_acceptsSelectedPair_of_source` uses explicit
canonical field, primitive interpretation, and verifier-equation agreements.
Matching the ACL2-extracted records to those premises remains a separate
cross-prover step. This includes the BLS and Tom point interpretations,
pairing, and the same challenge and device hash replies at their original
byte preimages.

The six-game theorem bounds the full Lean original score. An upper bound for
ACL2 full acceptance also needs its full event to imply the full Lean event
on the same run, with the original nonce, issuer, physical signing log, and
the exterior and other-plugin checks accounted for. The selected socket
projection supplies the selected checks.
