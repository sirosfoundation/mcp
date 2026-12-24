# Read one presentation

Read §§II–III at draft 7389141e ([CR-9 statement record](../Evidence/CR9.md)) alongside the definitions below. All indices start at zero.

1. For the disjoint example in Appendix C.C take six message coordinates, issuer descriptor ι, committed positions J = (1, 2, 3) and two members. DATE reads slot 0. Polynomial pseudonym reads slots (1, 2) in that order. `Family.selected` therefore gives positions (1) and (2, 3). The overlapping profile uses a different J. `Family.WellFormed` rejects a repeated slot *inside* one member and permits a shared slot *between* members.
2. `Installation.setup` draws a commitment parameter and independent component parameters. `Installation.atTape` computes one vector. `Family.project` passes the whole vector and the ordered subvector to the local public input. `familyWitness` sends only those openings. The joint view retains the setup and each missing proof separately. At size zero the family draws the empty tuple and has no checks.
3. `Installation.verify` checks registration, layout and context, core acceptance and every predicate. `relation` alone does not check registration or context. The core input has no predicate list except as encoded in the context. The family has no issuer, authentication relation or issuer secret.
4. `submitCore` uses the challenger’s core parameters and the other public coordinates plus original tape. `projectFamily` gets the core parameters and original tape. `readBoth` reads that same submission. `firstConflict` chooses one value mismatch across all occurrences. Qualification of the resulting client is explicit in `closes`.
5. `opens` retains the core randomizers and every auxiliary witness. `explains` asks one matched successful record to cover the full recovered vector and any required holder identity. It does not demand the same representative of a rerandomizable signature.

All operations are definitions. The walkthrough is a type and data-flow review, with the mathematical proofs deferred until after statement review.
