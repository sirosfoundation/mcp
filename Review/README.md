# Review preparation

The canonical Git branch intentionally retains the original attribution. It is suitable for identified review. It has **not** been cleared for anonymous distribution.

From the package root, choose a new sibling path and run the tool with the pinned Lean version.

```sh
lean --run Review/Prepare.lean ../review-staging
```

The tool refuses to overwrite an existing destination. It takes the [input manifest](Inputs.txt), omits Git history, local caches, canonical guides and producer records, replaces the cover note, and masks upstream paths, manuscript cross-references and old receipt revisions in the claims table. The Lean sources, license and notices stay intact. The staging tree is separate from the canonical checkout.

**Exit status 3 means hold.** The current snapshot produces 1,929 files with 1,891 marker hits by file, including the original legal notices. Source hash verification succeeds on the staged copy. A simple marker list cannot establish anonymity. Do not send this staging copy as a blind artifact.

A later anonymous release would require resolving attribution and submission requirements, checking any approved changes against the canonical source, a separate build and audit of the actual distribution, and manual inspection. This tool neither makes that decision nor removes copyright statements.
