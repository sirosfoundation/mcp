# Application module move

The control is `f33e38c1ec0086d6e09ed2426403b8ef3599cc03` (R1070). No file in the frozen statement closure moves. The application proofs now live in `CredProofs/Applied`. The five files in `CredProofs/Results` import their dependencies and re-export the results, including the 17 named aliases used by the paper. The one change to [layers.py](../Audit/layers.py) assigns Applied the existing layer e. No edge in the layer table changes. The applications that invoke the public Section VII theorem still import its index.

## Source result

Run the following from the root of a checkout of the move itself, commit `952f46d2527bf955ab82f536337f26f9643f73ac`, with the control commit in its Git history. Later scope proofs add four imports to the IV and V indices and introduce thirteen source modules. Those additions are outside the move comparison. The supplied output and source digests remain readable without it.

```sh
python3 Audit/sourceMove.py | diff -u Evidence/SourceMove.tsv -
shasum -a 256 -c Evidence/SourceMove.sha256
shasum -a 256 -c Evidence/Move.sha256
```

[SourceMove.tsv](SourceMove.tsv) records all 51 files. Git with rename detection reported 46 paired moves, no unpaired additions or deletions and two modified indices, VII and Concrete. The other three indices were untouched. All 191 changed lines equal the corresponding control line after substituting the listed dotted module paths. This includes imports, namespace openings and closings, exports and seven qualified references. The check compares all other bytes, including whitespace. [Move.tsv](Move.tsv) gives both module names and the two SHA-256 digests per file. R1071 exposed a dependency of two applications on the public alias for the after-shows theorem. Restoring the original import fixed the build in R1072 and preserved the original reference.

## Failed object comparison

The stronger claim of identical generated values failed. R1073 stopped on a generated macro name containing a flattened path. R1074 enumerated the two declaration sets. R1075 identified 206 differing values after dotted and flattened names were mapped. R1076 showed local notation parsers quoting their own names. R1077 failed during diagnostic elaboration. R1078 compared the expressions with a bijection on all declared names. R1079 inspected the resulting scope difference.

* [Relocation.tsv](Relocation.tsv) lists all 490 pairs, 447 renamed and 43 unchanged. Each target is obtained solely by replacing the listed module paths in dotted or flattened form. Every omitted or unexpected name fails the comparison.
* [QuotedNames.tsv](QuotedNames.tsv) counts 387 rewrites in 206 values. A rewrite requires a complete constructor expression for a name in that list, including any numeric components. Partial names, namespace prefixes and plain strings remain untouched.
* All 490 types matched after relocation. Of 490 bodies, 136 generated notation auxiliaries differed. [ChangedAuxiliaries.tsv](ChangedAuxiliaries.tsv) lists every such failure. In the PsClear notation for the empty table, for example, the generated binder scope changed from 1064006361 to 2738327406. Hygiene scope numbers and quoted binder names depend on the module name. These numbers could not be preserved by this move. No scope or metadata was erased.

The [object comparison](../Audit/relocation.py) remains a failed diagnostic requiring the original source and compiled object directories. It is separate from the release checks. Its failure is recorded alongside the [prior name rule](Repin.md). The release evidence uses the exact source substitution, the unchanged statement digest, a clean first-party build, the strict audit and fresh kernel replay. It makes no claim of byte-identical generated objects.

```sh
shasum -a 256 -c Evidence/Relocation.sha256
shasum -a 256 -c Evidence/QuotedNames.sha256
shasum -a 256 -c Evidence/ChangedAuxiliaries.sha256
```
