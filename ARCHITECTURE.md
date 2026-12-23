# Developing a credential or predicate against the specification

Use `import Spec` to state a provider's obligations. It exposes the algorithms, games and security conditions. Start with [the policy guide](Spec/README.md) to choose which clients and readers the claim covers. No credential implementation, proof of composition or certificate of a native predicate is available through this import.

The repository keeps the previously checked Lean sources in place. The new directories separate the mathematical statement from its proof and connect the two back to those sources. The original aggregation root is [Verification.lean](Verification.lean). It has no new dependencies.

## Choose a starting point

| Goal | Start here | Read next |
|---|---|---|
| Implement a credential core | [Core](Spec/Credential/Core.lean) | `Spec.Authenticates`, `Spec.Core.system` |
| Certify one or more predicates | [Family](Spec/Predicate/Family.lean) | `Spec.Family.member` or the [whole-family game](Spec/Predicate/Joint.lean) |
| Check the observable presentation | [Algorithms](Spec/Presentation/Algorithms.lean) | [Setup, verification and distribution equalities](Bridges/ExistingDefinitions/Algorithms.lean) |
| Review composition for a full family | [Finite readers](Spec/Composition/Readers.lean) and [honest views](Spec/Composition/Honest.lean) | [Assembly](Bridges/Composition/Assembly.lean) and [earlier types](Bridges/Composition/Endpoints.lean) |
| Check a whole-presentation comparison | [Observable law](Spec/Reuse/Observation.lean) | [Projection](Proofs/Reuse/Projection.lean), [reconstruction](Proofs/Reuse/Restoration.lean) and [separate core-change bounds](Bridges/Reuse/Core.lean) |
| Check the actual signer positions and predicate inputs | [Implementation examples](Vectors/README.md) | [Ordered lookup](Applications/Vectors/Wiring.lean) and [values and commitments](Applications/Vectors/Selection.lean) |
| Study the same-submission argument | [Recovery](Spec/Presentation/Recovery.lean) | [The union bound](Proofs/Recovery/Join.lean) and [the two routes](Proofs/Recovery/Routes.lean) |
| Check the actual issuer game | [Issuance](Spec/Credential/Issuance.lean) | [Connection to the stateful issuer](Bridges/ExistingDefinitions/Issuance.lean) |
| Compare the five operations | [Assumptions](Evidence/Architecture/Assumptions.md) | [Decisive lemmas](Guide/Reuse.md) and [all 20 entries](Evidence/Architecture/Operations.tsv) |
| Study native DATE and polynomial pseudonym readers | [Native interface](Spec/Predicate/Native.lean) | [Reader qualification](Applications/DatePm/Readers.lean) and the [three application comparisons](Bridges/ApplicationCorrespondence/OriginalTypes.lean) |

## Work with the interface alone

```sh
lake build Spec
lake env lean Audit/Architecture/SpecOnly.lean
```

For example, the following joint guarantee uses no type for a credential, issuer or credential proof. A family with one member has the same interface.

```lean
import Spec

open Spec ENNReal
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (f : Family F R U G Context L N P)
    (policy : f.Rules) (error : ℝ≥0∞)

#check (f.joint c policy).Knowledge error
```

The prover selects its statement after seeing setup. Its reader is chosen for that prover before sampling its tape. The reader must return openings and predicate witnesses against the same submission. See [the full independent consumer test](Audit/Architecture/SpecOnly.lean).

A core provider supplies a verification relation on a message vector, the credential proof method and a policy for eligible clients and readers. A predicate provider supplies its ordered selections, relations, proof methods and policy. Each installation must check the actual projections, binding client, context, issuer and resource assumptions.

[ProviderUse](Bridges/StatementCorrespondence/ProviderUse.lean) demonstrates both routes. The [new provider endpoint](Bridges/Composition/Endpoints.lean) `Bridges.Providers.installGeneric` has the exact type of `installMembers`. [The policy correspondence](Bridges/Composition/ProviderLaws.lean) states when the local provider hypotheses are equivalent after translation.

* `Bridges.Providers.installMembers` consumes local laws for the credential and each member, explicit hiding and binding, public and issuer closure, an early issuance phase and its query limit.
* `Bridges.Providers.installJoint` consumes a direct predicate-family guarantee under a replacement core. [Two checked examples](Audit/Architecture/Provider.lean) specialize the public and issuer routes using knowledge alone for the local proofs. They use different programs. Neither needs the old authentication guarantee.

## How to read the layers

1. [Spec](Spec.lean) contains data and propositions. Statements such as `Spec.Composition` are obligations indexed by an installation. Arbitrary choices of fields do not make those propositions true.
2. [Proofs](Proofs.lean) gives generic bound calculations for readers, issuance, honest execution and changes of observation. Applying these bounds to a protocol requires the [installation lemmas](Guide/Reuse.md). It also assembles native certificates. Its only first-party inputs are `Spec` and other generic proofs.
3. [Applications](Applications.lean) connects the native reader interface to BBS, PS and the typed keyed BBS# extension. The native guarantee starts with compatible evidence. Each application still supplies its own method for obtaining evidence and accounting for its failures.
4. [Bridges](Bridges.lean) connects the new vocabulary to the original library. It includes the three application comparisons. To use only the independent-setup route, import `Bridges.Composition.Endpoints` or `Bridges.Reuse.Endpoints` directly.

The independent-setup statements concern a fresh typed presentation. They contain no shared oracle. A common native reader implication in the shared logical oracle model does not equalize the three replay arguments, issuance policies, costs or simulators.

## Reproduce the checks

Use the pinned toolchain and dependency revisions. Start with an unset `LEAN_PATH`. The audit scripts use Bash and Python 3.

```sh
lake build
lake build +RunAudit
lake exe audit
lake env bash Audit/Architecture/Check.sh
lake env bash Audit/Composition/Check.sh
lake env bash Vectors/check.sh
lake env bash Vectors/check-selection.sh
lake env bash Audit/Architecture/Replay.sh
```

The first audit retains the original declaration, dependency, interface and named tests. The second checks the isolated specification, direct provider examples, additions, original-type correspondences, dependency paths and the 20-entry operation table. The [composition checks](Evidence/Composition/README.md) examine the additional exact endpoints and first-party dependency paths. The two vector suites exercise examples and developer-supplied records. The last command asks the toolchain's `leanchecker` to replay a single root containing the original and new modules from a fresh environment. The separate comparison against the archived baseline requires its own compiled tree and the approved preservation checker.

See [the evidence guide](Evidence/Architecture/README.md) for what each check establishes, the measured results and the remaining conditions.
