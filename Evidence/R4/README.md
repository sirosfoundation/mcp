# Proposed sources after independent review

Use the [Section IV reservations](IV/README.md) for the revised 5406e4f candidate. This branch changes planning material only.

The plan and tables in this directory are the initial planning snapshot for 099af6f. They are separate from implementation provenance. They do not set scope or authorize work. The current [statement map](../Statements.tsv) and [review response](../R3/Response.md) take precedence.

After review and an explicit freeze, seek the corresponding result in the read-only 40fe5d30 library first. Adapt the smallest relevant argument in the owning layer, using descriptive names for helper lemmas. Record each source's original qualified name, exact file and line, digest and actual new name in the provenance register. Paper-facing proofs remain under Proved. Keep the existing library outside all imports. A missing premise or unprovable bound goes back for a statement decision. It must not be changed by a proof author.
