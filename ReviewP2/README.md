# P2 · What a date comparison needs from the credential

**Decision for review.** Keep the finite Proposition 11. Add a conditional Level B example alongside it. The public verifier and reader here use the existing typed DATE protocol. The credential core, its extraction guarantee, supply of compatible second responses and security of specific binding clients remain explicit inputs. This is a quantitative implication with a standalone lower bound. It does not assert an unconditional, efficiently secure instance of all those premises.

## The claim a verifier can read from a difference

Let a,b be the canonical representatives of two signed scalars modulo the prime r. One DATE proof checks that the representative of b−a lies in [0,D]. The intended predicate is ordinary a ≤ b and requires openings to **both** submitted commitments. The key distinction is between a valid opening of the difference and a valid explanation of the two dates.

* [Arithmetic](../P2/Domain.lean) is exact. On [0,A] × [0,B] with A,B < r the two tests are equivalent throughout the rectangle exactly when B ≤ D and either A = 0 or A + D < r. On the square [0,D]² the condition becomes 2D < r. Equality at the positive threshold admits wraparound. For soundness on one recovered pair, a + D < r suffices. For completeness on ordered inputs, b ≤ D suffices.
* [The scheme](../P2/Native.lean) commits as m·g + ρ·h. Subtraction gives a commitment to the difference using the difference of the blindings. The public challenge function is an independently sampled parameter with a typed address. Each local proof submits a single response. The parameter law and coins are explicit. This is the independent-setup model with no common oracle programming permission.
* [Plan](../P2/Setup.lean) holds one registered issuer type, two signed attributes, a public request and the two native DATE windows. The first predicate fixes the order of the signed coordinates. The second requires b ≤ H with 0 < H < D, using the existing later slot. Each bound fits in the scalar field and is below 2³². With g nonzero and both values in [0,D], [testsOrder](../P2/Strict.lean#L120-L131) proves that the actual directly generated comparison proof verifies exactly on ordered inputs, for every seed, opening and mask. This last assertion concerns honest generation.

## Why the standalone contract can fail

Take a = r−1 and b = 0. The representative of the difference is 1, and the later value satisfies the deadline. The writer uses the actual algorithm with both openings on its tape. The retained and enlarged standalone verifiers accept for every draw. Ordinary order is false. Even a compatible second response is available for that particular retained writer, with zero partner miss, by [notPairFailure](../P2/Checks.lean#L57-L63).

A standalone reader that succeeds on this submission must return a different value at at least one of the two original commitments. [Lower](../P2/Lower.lean) constructs the comparison client, including the same public parameters, randomizers and reader law. [Separation](../P2/Separation.lean) proves, for **every** reader in either experiment,

`1 ≤ Pr[standalone miss] + Adv_bind(comparison client)`.

Thus an error ε with ε + β < 1 is unavailable for any class covering this writer and bounding all corresponding admitted comparison clients by β. There is no assumption of pointwise or perfect binding. The projected writer is independent of the supplied credential proof body. One may submit a missing core proof, which the full verifier rejects. The projection still has to be covered **if** the original writer is admitted and the Route A projection rules apply. To force the smaller suite through the larger one also requires retained-block closure. A different contract or a class omitting this projection need not exhibit the separation. This is a statement about Paper A's standalone game. It carries no implication that PAC Definition 8, which can admit core dependencies, fails.

## P2-K · Authentication in the opening experiment

[Agreement](../P2/Agreement.lean) and [Recovery](../P2/Recovery.lean) use the credential reader for the signature, vector and both original openings. A compatible response to the actual retained DATE proof lets the existing Digits.read recover the difference opening or a native exceptional relation. A conflicting value or that exception leads to one explicit binding client. No blinding equality is required for value binding. The resulting reader returns the core openings. Its guarded conclusion initially gives order only if the first date cannot wrap.

[Knowledge](../P2/Knowledge.lean) requires the first-date margin for **every** authentic record under the registered key. Requiring a ≤ D suffices. The authentication relation need not check order. A policy enforced only during issuance would be insufficient here because openedTrial has no log. All projections must be admissible on their actual tapes and the output reader and comparison client must be admitted.

| Term | Required bound |
|---|---|
| C | Missing authentication or individual openings on the actual core projection |
| M | Failure to provide a compatible response on the retained projection |
| B | Earlier binding client, including the native exceptional output |
| M★, E★ | A single deadline response routine bounds its miss and exceptional output on its actual admitted local class |
| J | Incremental binding client for matching the added predicate |

[Deadline](../P2/Deadline.lean) derives independent qualification with cost M★ + E★. A second response is reader evidence and need not be a second accepted submission at the same fixed challenge function. The assumptions provide a routine subject to the stated access and class, without silently granting a new oracle or a rewind. For an unrestricted local class the writer may choose commitment parameters. The small-error hypotheses must be justified for the actual class.

[Survives and contrast](../P2/Extension.lean) use S9 on the canonical addition. Earlier opening loss is bounded by C + M + B. Extended opening loss is bounded by C + M + B + M★ + E★ + J. The positive and negative conclusions concern this same extension. For a useful quantitative gap the positive sum must be small as well as ε + β < 1. No choice of small bounds is asserted for every system.

[Strictness](../P2/Strict.lean#L47-L116) is a separate check. Under registration and credentials on (0,0) and (0,D), the first remains eligible and the second is excluded. On actual packets, given verifying credential bodies and a nonzero message generator, the second is accepted before the addition and rejected after it. Domain nonemptiness alone does not establish a concrete provider's security.

## P2-L · The real successful log

[Policy](../P2/Policy.lean) propagates the first-coordinate condition from every permitted signing request to every successful log entry, including executions with refusals and early termination. For the actual projected wallet, a guarded authentication is either for a logged vector, giving the needed margin, or is covered by the actual forwarded issuer client. The reader never gets the secret key or log.

[Logged addition](../P2/Logged.lean#L33-L59) applies S11 under the matching key, public vector criterion, policy, actual marginal reader and forwarded client eligibility, and the original signing cap. For one wallet, earlier logged miss is at most C + M + B + F, where F is the actual forgery probability. Unsupported acceptance is bounded by logged miss. Extended logged miss is at most the earlier miss plus M★ + E★ + J. There is one issuer reduction. This argument uses no universal authentication-domain premise.

[Support](../P2/Support.lean) asks a different question. On nonce-valid accepted originals, the earlier wallet's opening miss is at most unsupported acceptance plus guarded miss plus the probability of a supported guarded return lacking first-coordinate agreement. Agreement with some explaining row on the **first** date alone eliminates the last term. The row can depend on the return. Agreement on both dates is stronger. This conclusion supplies ordinary order for the returned values. It cannot certify log membership of the complete returned vector or give an all-prover knowledge theorem.

## Recommendation and checks

Use this as a credential-relevant explanation of the standalone requirement. The frozen perfect finite example remains the unconditional existence result. Neither standard PS nor randomized BBS is instantiated here. A concrete installation would need the domain on its actual authentication relation or a separate log argument, controlled compatible-response generation, and matching admission and binding assumptions. P1 uses an explicit shared table and replay execution. Joining the two requires new evidence connecting those experiments. No multi-wallet, physical hash or core replacement result follows.

The construction uses the original commitment, challenge, installation and Early interfaces, native Interval.verify and Digits.read, and the checked S9 and S11 proofs. The earlier guard argument, both projections, conditional separation and first-coordinate refinement are in this study. [Replay receipt](Evidence/P2.Verified.replay.txt) covers all 16 modules and the fresh root. The audit covered 1,614 distinct first-party declarations across 65 loaded modules, 17 designated roots and 23 rejected mutations.

## How to verify

This is a local research branch with two additive directories, `P2/` and `ReviewP2/`. The paper and the signed-off 529-file parent tree at [9c20b147](https://github.com/sirosfoundation/mcp/tree/9c20b1475a1837d05e8c7ae41acc3bfb7e997624) are unchanged. The parent's root verification script deliberately rejects extra files. Use the study command here. Use the parent script only on the unmodified parent.

From the branch root with the pinned Lean and Lake dependencies available, run

```sh
bash ReviewP2/verify.sh full
```

This checks parent source bytes and modes, the study inventory, the normal Lake library and all study sources. It regenerates the seven evidence tables, compares every entry, replays the individual modules and replays `P2.Verified` with `leanchecker --fresh`. The `compiled` option inspects existing compiled modules and compares the evidence tables without building or replaying. It is for a trusted existing build only.

The recorded checks used the verified parent cache, strict targeted compilation with four threads and warnings as errors, and separate replay jobs under Lean 4.36.0 on Linux. Compilation used a 12 GiB cap. Replay used a 20 GiB cap, one checker thread and a 64 MiB stack. No clean-machine claim is made. The source hashes from the proof host are in [CompiledSources.sha256](Evidence/CompiledSources.sha256). The source of this branch and the type hashes are pinned for review. Study integration, manuscript adoption and publication remain separate decisions.

| Evidence | What it establishes |
|---|---|
| [Proof links](ProofLinks.md) · [crosswalk](Correspondence.tsv) | Paper revision `30f33404`. Additional results are proposals for review. The classification of each claim is separate from its assumptions. |
| [Statements](Evidence/Statements.tsv) | Exported theorem types with kernel expression hashes, rendered types and collected axioms. The list includes generated facts. A generated declaration can lack a source range. |
| [Roots](Evidence/Roots.tsv) · [paths](Evidence/Paths.tsv) | The first-party closures and actual proof-body paths, including opaque proofs. A direct call is checked at the root itself. |
| [Exclusions](Evidence/Exclusions.tsv) · [controls](Evidence/Controls.tsv) | Forbidden dependencies are checked through both types and bodies. The controls inject or remove graph edges in memory and require the specific rejection. |
| [Dependencies](Evidence/Dependencies.tsv) · [environment](Evidence/Environment.tsv) | Direct study edges use t for type and v for value. A dash means no first-party edges. Module hashes cover first-party declarations in the imported environment. |
| [Scanner](Scan.lean) · [audit](audit.py) · [manifest](Manifest.sha256) | The checker inspects all loaded first-party declarations for unsafe declarations, admissions, new axioms or reliance on axioms outside propext, Classical.choice and Quot.sound. The manifest covers every study file except itself and pins the original inventory. |
