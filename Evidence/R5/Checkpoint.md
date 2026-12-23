# Section VII and the concrete appendix

## Earlier checks at 520852fb

The 37 concrete results include the attribution theorem after earlier presentations. All 107 paper propositions now have implementations with exactly the registered types, including 17 named results. See [Proofs](../Proofs.tsv) for the mapping and [Checks](../Checks.tsv) for R663–665.

The after-shows argument retains the earlier calls on the actual cache and counts verification on rejection. Its service comparisons cover the three single-credential profiles and the multiple-credential profile. In the latter the eager calculation preserves the funded prefixes, then defers signing until the first release. Aborted issues are included. The simulations and issuer comparisons have separate premises. An implementation of the registered conditional claim still requires concrete realizations U18–U33 before one can assert the result for a particular scheme without those hypotheses.

The combined audit checked 4,846 declarations across 257 modules at the results root. All 176 modules added to the statement closure replayed individually. The fresh replay of CredProofs.Results.VII also passed. The audit admits only propext, Classical.choice and Quot.sound. No placeholder was used. The [origin list](../ProofPorts.tsv) contains 473 links for 428 destinations, including adaptations that use the cited source as the starting argument.

## Revised checks at 20a2cb0

R678–680 cover [275 build and audit inputs](Inputs20.sha256). The strict audit checked 4,848 declarations across 257 modules, all 107 implementations and the locked statement manifest. All 176 proof modules passed individual replay, followed by a fresh replay of CredProofs.Results.VII. The 473 origin links now have 427 destinations after sharing the proof of the probability factorization. The change to completeness concerns the first failing stage. The concrete hypotheses remain separate.
