# Refactoring the credential and plugin proofs

**Planning snapshot · 16 December 2026**

**Reference revision** [`898dc3d7` · R1–R6](https://github.com/sirosfoundation/mcp/commit/898dc3d7bc0bf851fba0bed50feaa2931caedb00)

The objective is to let a provider add a credential core or a predicate plugin by supplying its own proofs and an installation, while leaving previously certified components unchanged. The repository should make it easy to check that claim by reading the interfaces and following the dependencies.

This branch records the proposal. Implementation should follow the decision on G0–G4 and the choice of a stable manuscript citation pin. If the finite-family work stops at a narrower result, record that boundary in the baseline. Keep the published proof revisions available for citation throughout the migration.

## Two tests for the design

1. **Replace the core.** Install PS in place of BBS. PS supplies its own authentication, disclosure, opening and local proof arguments. Both installations use the same DATE implementation and local theorems. Recheck the new issuer, admission policy, context, transcript, projected prover and applicable costs. Require no change to DATE.
2. **Add a plugin.** Keep the core and DATE fixed. Add the polynomial pseudonym plugin in both the [overlapping](etsi-ts-1194762/lean/device-binding/DeviceBinding/DatePmOrdered.lean) and [disjoint](etsi-ts-1194762/lean/device-binding/DeviceBinding/DatePmDisjoint.lean) layouts. Check the actual signed coordinates and polynomial coefficient order. In the overlap test DATE reads signed coordinate 1 and the pseudonym reads [2, 1]. In the disjoint test they read 1 and [2, 3] respectively. Recompute any affected prefix, digest and reduction bounds. Require no change to the existing core or DATE proofs.

The [two-plugin comparison](etsi-ts-1194762/lean/device-binding/DeviceBinding/DatePmComparison.lean) identifies plugin views, verifier decisions and reader outputs under matched inputs. Each real installation still has to justify its inputs. Changing the issuer can change the context and challenge addresses.

## Proposed ownership and dependencies

The rows describe responsibilities. Decide the final Lean namespaces and Lake package boundaries after mapping the imports. Start within the existing packages.

| Area | Owns | Existing starting points |
|---|---|---|
| Foundations | Algebra, encodings, commitments, probability, oracle programs, cache projection and replay | [OracleImage](etsi-ts-1194762/lean/socket/Socket/Credential/OracleImage.lean), [OraclePartition](etsi-ts-1194762/lean/socket/Socket/Credential/OraclePartition.lean) |
| Credential contract | Ordered authenticated vector, issuer and domain, disclosures, committed openings, exceptional evidence and issuer interface | [Scheme and Frame](etsi-ts-1194762/lean/socket/Socket/Credential/Interface.lean), [public witnesses](etsi-ts-1194762/lean/socket/Socket/Credential/PublicWitness.lean) |
| Plugin contract | Ordered selection of commitments, local relation and witnesses, input promises, local reader and exceptional outcomes | [Pair.Sound](etsi-ts-1194762/lean/socket/Socket/Credential/Pair.lean), [plugin addition](etsi-ts-1194762/lean/socket/Socket/Credential/PluginExtension.lean) |
| Composition | Conditional guarantees, extension rules, cost accounting and reduction construction, separated by experiment | [Typed exchange](etsi-ts-1194762/lean/socket/Socket/Credential/TypedStateExchange.lean), [replay recovery](etsi-ts-1194762/lean/socket/Socket/Credential/PairReplayContract.lean), [tagged privacy](etsi-ts-1194762/lean/socket/Socket/Credential/TaggedCoverage.lean) |
| Core implementations | Scheme-specific key, signing, verification, honest prover, extraction and simulation arguments | [BBS](etsi-ts-1194762/lean/socket/Socket/Credential/BbsPublic.lean), [PS](etsi-ts-1194762/lean/socket/Socket/Credential/PSSound.lean) |
| Plugin implementations | Predicate mathematics, native prover, verifier, extraction and simulation | [DATE range port](etsi-ts-1194762/lean/device-binding/DeviceBinding/DateRangePort.lean), [DATE role](etsi-ts-1194762/lean/device-binding/DeviceBinding/TaggedDate.lean), pseudonym and device components |
| Installations | Wiring, common setup, issuer promises, nonce, context and digest, actual schedule, verifier and exposed observations | [Live DATE presentations](etsi-ts-1194762/lean/device-binding/DeviceBinding/TaggedDateLive.lean), [tested recovery](etsi-ts-1194762/lean/device-binding/DeviceBinding/DateRecomputedRecovery.lean), [PS device application](etsi-ts-1194762/lean/device-binding/DeviceBinding/PSFourEndpoint.lean) |
| Assurance | Statement inventory, historical aliases, dependency tests, proof audits, receipts and citation map | [PS dependency regression](etsi-ts-1194762/lean/device-binding/scripts/CheckPSDateDependencies.lean), [Socket audit](etsi-ts-1194762/lean/socket/scripts/AxiomAuditSocket.lean), [device audit](etsi-ts-1194762/lean/device-binding/scripts/AxiomAuditDevice.lean) |

Foundations have no dependency on a concrete scheme. Contracts use foundations. Composition consumes contracts. Concrete providers implement the contracts independently. Installations import the selected providers and the relevant composition theorem. Audit and compatibility entry points can import the assembled results. Lower layers should never import those entry points.

Check both module imports and the constants used in declaration types and bodies. An import can expose unused code. A shared arithmetic lemma can have a historical scheme-specific name. Record the reason for each permitted exception and distinguish the direct PS proof from the [W4 path](etsi-ts-1194762/lean/device-binding/DeviceBinding/DateTransferredChoice.lean) that deliberately reuses earlier BBS privacy.

## First pilot · Give DATE a neutral home

Today [`PSDate.Privacy.date_law`](etsi-ts-1194762/lean/device-binding/DeviceBinding/PSDatePrivacySlot.lean#L41) uses [`PS.uniform_bind`](etsi-ts-1194762/lean/socket/Socket/Credential/PSSimulation.lean#L21), a probability lemma about permuting uniform samples. [`TaggedDate.simulation`](etsi-ts-1194762/lean/device-binding/DeviceBinding/TaggedDate.lean#L36) makes that DATE law available to both cores. This is a useful first migration because the provider boundary is already visible in the proof.

1. Inventory callers of both declarations. Trace the dependencies through [G2DateSlot](etsi-ts-1194762/lean/device-binding/DeviceBinding/G2DateSlot.lean), including interval arithmetic and the full challenge word.
2. Give the uniform-sampling lemma a neutral owner. Move the DATE tape, transcript, simulator and local law together into a plugin module. Keep the existing import paths and public names working through small compatibility modules.
3. Point the [BBS](etsi-ts-1194762/lean/device-binding/DeviceBinding/TaggedDateBbs.lean) and [PS](etsi-ts-1194762/lean/device-binding/DeviceBinding/TaggedDatePS.lean) installations at the same DATE module. Keep scheme-specific setup, auxiliary inputs, tags and rejection behavior in their adapters.
4. Check that the neutral DATE law no longer depends on a credential simulator. Confirm both live paths reach that law and their own core proof. Retain the W4 positive control and run the [standalone PS example](etsi-ts-1194762/lean/device-binding/DeviceBinding/PSDateStandalone.lean).

Stop the pilot if moving the lemma requires another hypothesis, a changed distribution or a stronger public interface. Record the precise dependency and decide separately whether it warrants new mathematics.

## Preserve the meaning of each result

| Boundary | Invariant to check before accepting a move |
|---|---|
| Independent setup and shared logical oracle | Keep distinct setup laws, reader inputs and public observations. Preserve the difference between [two real views](etsi-ts-1194762/lean/socket/Socket/Proofs/S3/One.lean#L66), [bounded-observer simulation](etsi-ts-1194762/lean/socket/Socket/Proofs/ZKT/Theorem.lean#L37) and simulation exposing the final cache. |
| Honest execution | Preserve issuer refusal, preparation, early and late stops, every attempted read, repeated and prior replies, the actual decision and the final table. Check [fixed-oracle completeness](etsi-ts-1194762/lean/socket/Socket/Proofs/Tree/S1Tree.lean#L63) and [live replay](etsi-ts-1194762/lean/device-binding/DeviceBinding/HonestPairSchedule.lean#L86) separately. |
| Recovery and issuance | Preserve the unfiltered original law, successful raw log, nonce, packet, actual reader outputs and replay access. Keep the [shared-coordinate result](etsi-ts-1194762/lean/socket/Socket/Credential/PairReplayRecord.lean#L120), the distinction between an authenticated vector and the exact signing reply, and the difference between a missed recovery and an unsupported original. |
| Assumptions and cost | Preserve generator and domain assumptions, permitted simulator inputs, public versus keyed verification, exceptional cases, query caps and reduction terms. Keep pair and tree costs distinct. Retain explicit public recomputation tests wherever acceptance alone does not enforce them. |

The concrete BBS example uses the draft-15 equation with committed disclosure. BBS+ remains a prospective core. The separately studied keyed BBS# example has a narrower contract. Record unsupported properties explicitly for each provider.

## Migration sequence

| Stage | Deliverable | Exit condition |
|---|---|---|
| F0 · Freeze | Choose the citation revision. Record public names, fully elaborated types, original source anchors, package and toolchain digests, and matching receipts. | Each cited result has an owner, an experiment and a reproducible baseline. |
| F1 · Map | Build the import graph and declaration dependency map. Classify dependencies by the eight areas above. Propose the smallest module moves and a compatibility policy. | Reviewers can identify cross-layer dependencies, cycles, intentional reuse and the order of moves. |
| F2 · Pilot | Perform the DATE migration above in one reversible change. | Both core installations and old callers pass. The dependency checks distinguish direct proofs from deliberate transfer. |
| F3 · Separate | Move remaining shared helpers and contracts first. Migrate core and plugin providers in parallel once those imports are stable. Keep installation-specific adapters together. | Each provider can be checked against its declared dependencies. Both design tests pass. |
| F4 · Verify | Update audit roots, dependency checks, documentation and a map from old declarations to their new locations. | Compare the cited statements and assumptions, verify affected downstream clients, and archive the reviewed revision with its receipts. |

Use a separate commit per migration unit. Reuse earlier checks when source, toolchain, options and dependency digests match. Recheck changed modules and affected dependents, including downstream clients importing the old names. Preserve earlier receipts. If an endpoint changes, isolate that change for separate review before continuing.

**First decision after the baseline is frozen.** Review F0–F1 and estimate the DATE pilot from the measured dependency graph. Choose package splits and the wider migration budget only after the pilot. ACL2 migration, new cryptosystems, new security claims, manuscript changes and standards edits remain outside this plan.
