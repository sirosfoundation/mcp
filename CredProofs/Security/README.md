# Scheme obligations · reserved P3 locations

The [module list](../../Evidence/R4/IV/Modules.tsv) reserves places for future security arguments. This is a partial ownership map. A row is neither an implementation nor a claim that the scheme satisfies a paper premise. Work on concrete providers is outside the Section IV checkpoint.

| Provider | Planned owner under Security | Boundary to check later |
|---|---|---|
| Commitment | `Pedersen/Binding`, `Pedersen/Hiding` | Identify the realization of the abstract commitment. Keep admissible binding clients separate from hiding with public parameters. |
| BBS | `BBS/Issuance`, `BBS/Supply` | Check the actual signing law. Separate the private auxiliary signature and the public sample. |
| PS | `PS/Issuance` | Give the signing support for the specified key distribution. |
| Typed keyed extension | `Keyed/Issuance` | Retain different holder and issuer bases and the requirement that a single row match the holder and vector. |
| DATE | `Date/Opening` | Keep the local exception when reading a selected opening. |
| Polynomial pseudonym | `Pseudonym/Openings` | Preserve coefficient order. Cross-role opening agreement belongs to the installation. |

P3 has access to L0–L3 and P1. It cannot reach any paper statement or generic proof, even indirectly. The later results layer joins provider evidence to theory and checks the [installation obligations](../../Evidence/Obligations.tsv). The shared logical oracle and the independent-setup model require separate justifications.
