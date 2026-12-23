# Paper proof progress

The approved source is `freeze-20a2cb0`. The [index](Proofs.tsv) uses the current appendix labels. [Receipts](Checks.tsv) R678–680 cover the revised source, strict audit and replay. Earlier receipts identify the corresponding results before the change of paper revision. Counts exclude the 21 interfaces.

| Package | Proved | Named results | Earlier receipts |
|---|---:|---:|---|
| IV and B | 34/34 | 5/5 | R456–458 |
| VI and E | 23/23 | 7/7 | R485–486, R488 |
| V and D | 13/13 | 4/4 | R540–542 |
| VII and C | 37/37 | 1/1 | R663–665 |
| Total | 107/107 | 17/17 | |

Completeness now partitions rejection by the first failure. The proof applies the two bounds conditional on reaching their stages and separately recovers these hypotheses from pointwise bounds. It also covers prefixes of probability zero.

Proofs for all conjuncts in 20/20 [matrix entries](Matrix.tsv). Each entry retains its own premises, including renewed qualification of surviving readers after removal.

## Attribution after earlier shows

| Check | Stage | Targeted receipts |
|---|---|---|
| Prior table, accounting and issuer comparison | Checked under stage premises | R613–624 |
| One credential per slot, all three profiles | Stage proved | R630–634 |
| Multiple credentials, budget on stopped batches and cached releases | Checked | R637, R640, R642 |
| Multiple credentials, eager path and four verifier reads | Checked | R644–645, R647 |
| Multiple credentials, replace displays using the actual journal | Checked | R649, R651 |
| Multiple credentials, defer signing until first release | Checked, including partial refusals on release | R654–655, R657, R659–660, R662 |
| End-to-end conditional theorem | Passed, including fresh replay | R663–665 |
| Realizations U18–U33 | Pending after the theorem | |

The rates and replay calculations are complete. Each realization requires its own algorithms and discharges. The 107 statements alone give no assurance that all the installation hypotheses hold.
