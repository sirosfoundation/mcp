# Review the connection between the paper and the implementation

Read [the paper guide](Paper.md) and [the 20 cells](Reuse.md) for the numerical statements and the original lemmas they use. Use this checklist when reviewing an installation or considering a change of proof edition.

## Which direction is proved?

| Check | Direction | Boundary |
|---|---|---|
| [Core and individual predicate laws](../Bridges/Composition/ProviderLaws.lean) | Both ways for the stated statement conversions and translated policies | `localLaws_iff` needs a section of the input map. `head_iff` and `member_iff` construct it on the actual raw input shapes. A restriction to honestly generated statements alone cannot discharge an unrestricted prover obligation. |
| [Family game](../Bridges/ExistingDefinitions/Joint.lean) | Both ways at the translated policy | This says which family game is being used. It gives no automatic certificate for a subfamily. |
| [Honest setup and output](../Bridges/Composition/Honest.lean) | Round trip for the installed methods, then sufficient conditions for the full view | Check component independence given setup. [The proof](../Proofs/Composition/Views.lean) identifies the actual full law and verifier. A tuple of marginal distributions alone is insufficient. |
| [Public and issued clients](../Bridges/Composition/Clients.lean) | The actual closure conditions imply the requirements of the generic comparison | There are separate closures. Neither the reverse implication nor closure under arbitrary access is required. |
| [One successful issuance](../Bridges/Composition/Knowledge.lean) | Qualified issued readers and the actual forger imply a logged guarantee, which bounds unsupported acceptance | Check [the original run and budget](../Bridges/ExistingDefinitions/Issuance.lean). A reader may see the permitted wallet state and nonce. It need not be a transcript-only algorithm. |
| [Honest core change](../Bridges/Reuse/Core.lean) | For every valid new input, find an eligible comparison input for the old request | The key may change. The comparison witness is never passed to the public simulator. The proof does not provide a converse, or an algorithm for finding that witness. |
| [Honest predicate change](../Bridges/Reuse/Predicate.lean) | Project the real and simulated laws, bound the retained rejection event, and restore the added output where needed | The actual retained request, key, witness and commitment positions must be preserved. Projecting a conjunction need only preserve one direction of rejection. |
| [Reader restriction](../Proofs/Recovery/Forget.lean) | From eligible opening recovery on the retained subsystem to the requested witnesses | This cannot produce the retained reader from an earlier proof about a larger system. |
| [Native predicate readers](../Applications/DatePm/Readers.lean) | Compatible original evidence implies the local witness conditions | The common reader uses the existing DATE and polynomial qualification. Each application establishes its own compatible-evidence and cost arguments. |
| [Layout validation](../Applications/Vectors/Selection.lean) | Both directions for dimensions and structural conditions, then exact values for a typed request | No equivalence between a list of positions and a whole credential profile is claimed. |

## How to challenge a result

* Start with the actual protocol in [the assembly](../Bridges/Composition/Assembly.lean). Identify the reading, the real scoring events and the tested binding report. [Alignment](../Bridges/Composition/Reading.lean) must hold before invoking [the generic bound](../Proofs/Composition/Readers.lean). Merely choosing unrelated game and view fields cannot establish their provenance.
* Look up the result in [the dependency table](../Evidence/Composition/Dependencies.tsv). A body path records evidence of use. Check the precise lower-level lemmas shared with the earlier proof. The combined endpoint's closure can contain obligations from other conjuncts. For VI.C use the separate routes to assess property independence.
* For a claim of reuse across credential cores, inspect [the native reader premise](../Spec/Predicate/Native.lean), then each application's proof. The common theorem already handles ordered projections. The three experiments retain different challenges, issuer obligations, record matching and simulator inputs.
* For a proposed change to an implementation, start with the [examples](../Vectors/README.md). A successful structural test only establishes the relevant input arrangement. Admission, signing, predicate truth, binding and the actual security games are further checks.

## Status

Use `d5a8d5af` as the development reading edition. The paper keeps `40fe5d30` through submission. The specification presents the installed definitions. The independent-setup results combine generic calculations with concrete sampling, projection, reader and issuer lemmas. See [the policy requirements](../Spec/README.md) before interpreting a knowledge bound.

Before deciding whether to freeze this edition, build on a clean machine and run a fresh kernel replay with [the full driver](../Audit/Composition/Edition.sh) using `--fresh`. Keep the toolchain and dependency revisions pinned. Record the source revision, build and replay results, and any failures. The earlier segmentation fault remains unexplained.
