# What the composition audit checks

[Paper guide](../../Guide/Paper.md) · [Provider obligations](../Architecture/Assumptions.md) · [Examples](../../Vectors/README.md)

The original proofs and the earlier architecture checks remain available. This directory records the additional derivations for independent setup. The development edition leaves the draft's proof references intact. Run commands from the root with the pinned dependencies.

## Read one row

```sh
python3 Guide/find.py --cell add completeness
```

The new endpoint has the exact type of `Increment.addOne`. The cost of the new predicate is charged only on retained successes, giving **F + (1 − F)γ**. Read the [specialization](../../Bridges/Reuse/Predicate.lean), then the [conditional calculation](../../Proofs/Reuse/Restoration.lean). The event estimate uses the original `Increment.additional` lemma. Auditing the entire dependency closure makes this use visible.

## Evidence tables

| File | How to interpret a row |
|---|---|
| [Matrix](Matrix.tsv) | One of 20 independent-setup cells, with the original identifier, earlier endpoint, new endpoint and a generic theorem reached from the new proof body. The recorded theorem is one step, not a proof of the cell in isolation. [The earlier matrix](../Matrix.tsv) retains all the conditions. |
| [Routes](Routes.tsv) | A new theorem, its literal type reference, a direct proof call, the number of required value paths and the number of forbidden results. Five operations, one provider route and two property-specific routes. |
| [Dependencies](Dependencies.tsv) | One reachable first-party theorem per endpoint, including generated theorems and the endpoint itself. `body_path` follows stored values only. `also_in_prior` checks membership in the earlier endpoint's closure over types and values. The same theorem can occur in multiple rows. |
| [Imports](Imports.tsv) | The complete transitive import closures of `Spec` and `Proofs`, with provider, pinned revision and direct edges in Lean order. `project` identifies local modules. Paths are omitted. |
| [Links](Links.tsv) | One explicit proof link in active source files of draft `3951da40`. Columns identify the section, file, line, macro, Lean destination and SHA-256 of that Lean source line without its line ending. |
| [Citations](Citations.tsv) | One unique target location. `declaration` means a declaration head, `inside` means an enclosing declaration and `script` means a standalone audit position. The two references to [line 57](../../Lib/DeviceBinding/SharpMixReplay.lean#L57) point inside the same replay theorem. |

## Run the checks

```sh
lake build
lake build +RunAudit
lake env bash Audit/Composition/Check.sh
```

[Routes.lean](../../Audit/Composition/Routes.lean) checks universe parameters and literal expression equality for each original and new type. The proof must call the listed step directly. Required ingredients must occur on paths through declaration **values**. The exclusions also inspect types. Each route excludes the 40 earlier aggregate results in the source list. The individual failure and privacy routes also exclude the other property's designated proof ingredients. The two endpoint checks use the original `Shared.Reliability.inheritAll` and `Shared.Transfer.inheritAll` types separately.

The type of `Bridges.Providers.installGeneric` is read from `installMembers`. Re-elaboration changed six generated binder names. Reusing the type avoids any exception in the comparison. The proof is separately supplied through `Bridges.Finite.assemble`, and the earlier proof is excluded. The other seven signatures are independently written. The [earlier application adapters](../Architecture/README.md) have a separate type comparison.

[Independence.lean](../../Audit/Composition/Independence.lean) imports each measured root in its own environment. The [checker](../../Audit/Composition/Check.py) verifies the provider of every object, direct edges, Git revisions and tracked package changes. It permits Lean, pinned libraries and their pinned transitive dependencies. The only first-party modules allowed under `Spec` are its own 16 modules. Under `Proofs` they are those 16 and the 15 generic proof modules. The original library remains outside both closures. The additional [physical isolation test](../../Audit/Architecture/Isolate.sh) checks a consumer with the original library removed from the search path.

[Sources.lean](../../Audit/Composition/Sources.lean) checks the referenced locations in the original environment. The Python check matches declaration heads and hashes all referenced lines. Without a local copy of the paper one can reproduce the target checks from the stored link table. With a local Git repository containing the draft, compare the actual source calls too.

```sh
python3 Audit/Composition/Paper.py PATH_TO_LOCAL_PAPER_GIT
```

This optional reader uses `git show` at the named revision. It follows literal TeX inclusions and seven proof-link macros in this draft. It does not interpret arbitrary TeX or decide whether a prose assertion follows from a theorem.

## Scope of the counts

* The frozen manuscript inventory reports 53,301 declarations. The external preservation checker also examines auxiliaries in its own ordered roots. It sees 53,316 visible baseline names and 267 shadowed copies. The two counts use different boundaries.
* The separated predecessor adds 1,146 declarations. This edition adds another 431 including generated declarations in 28 modules. The total is 54,893 visible declarations in the external comparison. All preserved types, available values, assumptions and recorded instance data matched. The comparison needs the archived inputs and approved tool. A build of this directory alone cannot reproduce that historical diff.
* The [architecture inventory](../Architecture/Additions.tsv) covers all 1,577 additions. The [original audit](../README.md) still checks 59 direct references, 20 earlier matrix cells, 19 dependency and interface tests and 285 names in eight extension scripts. The new dependency table contains 1,311 endpoint–theorem rows. They are not 1,311 new theorems.
* The 411 explicit draft references resolve to 262 locations in 191 files. Of the 411 references, 378 start at declaration heads, two lie inside a proof and 31 refer to audit scripts. The checks concern the referenced lines of the frozen sources. None changes the citation pin.

## What this evidence supports

All 20 cells now use a generic step in a separate checked derivation, with the original theorem statements preserved. The mathematical force varies by row. Assembly relies on real alignment, eligibility and score identities. Reuse on honest executions relies on real and simulated projections as appropriate. Removal knowledge still assumes an eligible reader for the retained subsystem. Its generic step forgets evidence that is no longer requested. A certificate for a larger system cannot supply that reader in general.

Earlier lemmas for the actual typed construction remain in the bridges. A dependency path shows use, and type equality shows the result has exactly the earlier assumptions and conclusion. Neither establishes that the generic rule suffices without the concrete premises or that every installation satisfies them. The native shared-oracle applications have their own scope and rely on the earlier shared predicate-reader argument.
