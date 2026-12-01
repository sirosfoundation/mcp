# Proofs for Annex A of ETSI TS 119 476-2

This folder holds the machine-checked proofs for clause A.9 of Annex A ("BBS with
Committed Disclosures") of ETSI TS 119 476-2: the ACL2 books and the Lean developments behind
the statements that Table A.9.4.1-1 cites. The proof artifacts are not part of the document;
they are hosted separately.

| Folder | Content | Check |
|---|---|---|
| `acl2/` | ACL2 8.7 books for the pseudocode, including the pseudonym verifier and its envelope and socket premises | `./check.sh` |
| `lean/star/` | Statement JX: the star extractor, which gives transcript pairs for the BBS proof and every range proof of one accepted presentation in the random-oracle model (Lean 4.36, VCV-io `main` at `1527575`) | `lean/star/scripts/check-star.sh` |
| `lean/star-sharp/` | The sharper analysis of the same star extractor: loss d(q+m)/N and at most 1 + d(q+m) expected runs, where d is the largest number of proofs sharing a hash input; for the annex (d = 1), loss (q+k+1)/N and at most 1 + q + k + 1 runs. Requires `lean/star` by path | `lean/star-sharp/scripts/check-star-sharp.sh` |
| `lean/agm/` | Theorem B: straight-line joint extraction in the algebraic group model with random oracles, for the BBS proof and the range proofs over G1, from one run of an algebraic prover, with named reductions to discrete logarithms and to issuer-key recovery. Requires `lean/star` by path | `lean/agm/scripts/check-agm.sh` |
| `lean/socket/` | Statements SOCK (clause A.9.4.17): the plugin socket. For a presentation of one credential whose plugins bring their own completeness, soundness and privacy as hypotheses: completeness, joint extraction (transcript pairs and one-round or multi-round transcript trees), unforgeability with issuance before the request nonce, unlinkability against a colluding issuer, and simulation zero knowledge for an honest issuer, as conditional bounds in the random-oracle model. The socket README maps the general multi-round results to their Lean declarations. Requires `lean/star` and `lean/star-sharp` by path | `lean/socket/scripts/check-socket.sh` (32 of 32 top theorems proved, exit 0) |
| [`lean/pseudonym/`](lean/pseudonym) | Pseudonym pair-slot composition (PM-SOCK), static DDH output reduction (PM-DDH), and linear observations after discrete logarithms (PM-PQ). The package README identifies the theorems, ACL2 counterparts and remaining premises. | `lake build` and `lake env lean scripts/AxiomAuditPseudonym.lean` in that directory |
| `lean/jx/` | The first joint extraction, for one BBS proof and one plugin proof with two forks in sequence (Lean 4.31, VCV-io `v4.31.0`); kept for reference, superseded by `lean/star/` | `lean/jx/check-jx.sh` |

The ACL2 books model the Annex A
pseudocode in ACL2: Sign, Verify, ProofGen, ProofVerify and their Core operations, ProofInit,
ProofFinalize, ProofVerifyInit, ProofChallengeCalculate, PrecomputeCommitment,
messages_to_scalars, create_generators, the encodings and the domain separation tags. The
groups G1, G2, GT and the pairing are one abstract curve model. About this model the books
prove that the profile refines BBS (draft-irtf-cfrg-bbs-signatures-15, "BBS-15") and that the
mixed-message map is binding and validated. They prove that the proof encoding and the
challenge input are injective, and that the commitments are binding. They prove completeness
of signing and of proof generation, and extraction (special soundness) from two accepting
proofs with distinct challenges. They prove presentation-context binding and the identity-value
rule. Privacy is proved as a bijection between the randomness the pseudocode accepts and a
set of proof tuples that depends on no witness value. Hash collisions appear as explicit
conclusions, not as assumptions.

The books also model clause A.7.1 (the presentation envelope: schemas, issue, requests, the
statements, present and verify_presentation) and clause A.7.3 (the range proof and its date
instance). About these they prove the range proof's bases, acceptance, completeness,
extraction without wraparound, privacy, encoding and challenge binding; the dates, the date
parameters and the age checks; the binding of the envelope encodings, the disclosure states and
plugin views, and the completeness of the envelope. An end-to-end theorem (DR-TOP) joins the
BBS extraction (CD-10) and the range-proof extraction (RP-4) for an accepted presentation with
a date-range entry.

The books in `a7/socket/` state the binding rules of clause A.7.1.9 for any plugin as
constrained functions, with the date-range plugin as witness, and prove on the pseudocode the
premises that the socket statements take (SOCK-P) and the completeness of the envelope for any
plugins whose provers are complete (EV-C).

## Statements

Each identifier is one row of Table A.9.4.1-1. All paths are under `acl2/`, except those of
JX, which are under `lean/star/` and `lean/star-sharp/`, and those of SOCK-1 to SOCK-4,
SOCK-2T, SOCK-U and SOCK-UT, which are under `lean/socket/` (its README gives the lines).
The [pseudonym statement index](lean/pseudonym) covers PM-1 through PM-7, PM-TOP, PM-SOCK, PM-DDH and PM-PQ. The comments of the
books call EV-2 and EV-3 EV-2' and EV-3'; their theorem names begin with `ev-2-` and `ev-3-`.

| Id | Statement | Books | Theorems |
|---|---|---|---|
| G-1 | One curve model: G1, G2, GT, the pairing, the encodings and the subgroup checks as one `encapsulate`. Its constraints are listed under Assumptions. Extension: G1 and G2 are cyclic. | `curve/model.lisp` (derived facts: `curve/algebra.lisp`, `curve/pairing.lisp`) | constraints `curve-*`, e.g. `curve-g1-prime-order`, `curve-g2-bp2-nonidentity`, `curve-pairing-add-left`, `curve-pairing-add-right`, `curve-pairing-mul`, `curve-pairing-nondegenerate`, `curve-g1-decode-encode`, `curve-g1-subgroup-check` (theory `curve-laws`); cyclic extension: `curve-g1p-of-gen`, `curve-g1-gen-nonidentity`, `curve-dlog1-range`, `curve-g1-cyclic`, `curve-dlog2-range`, `curve-g2-cyclic` |
| MM-1 | CoreSign and CoreVerify equal BBS-15's on every input they accept and only add rejections. A returned signature is BBS-15's. | `mm/bbs15.lisp`, `mm/core.lisp` | `mm-1-core-sign-extra-rejections-bbs15`, `mm-1-core-sign-refines-bbs15`, `mm-1-core-sign-is-bbs15-a-e`, `mm-1-core-verify-extra-rejections-bbs15`, `mm-1-core-verify-refines-bbs15`, `mm-1-octets-to-signature-extra-rejections-bbs15`, `mm-1-octets-to-pubkey-extra-rejections-bbs15`; BBS-15 against BBS-12: `mm-bbs15-core-sign-vs-bbs12`, `mm-bbs15-core-verify-vs-bbs12`, `mm-bbs15-calculate-domain-empty` |
| MM-1b | Sign, Verify, ProofGen and ProofVerify are their Core operations on `messages_to_scalars` and `create_generators(L + 1, api_id)`. With every type OCTETS and L ≤ 2^64 − 2, the map is BBS-15's. | `mm/interface.lisp`, `mm/bbs15.lisp` | `mm-1b-sign`, `mm-1b-verify`, `mm-1b-proof-gen`, `mm-1b-proof-verify`, `mm-1b-proof-verify-original-indexes`, `mm-1b-all-octets-is-bbs15-map`, `mm-1b-sign-is-bbs15-core-sign`, `mm-1b-verify-valid-is-bbs15-valid` |
| NP-6 | `create_generators` refines BBS-15's: it is equal except for INVALID where BBS-15's output contains Identity_G1, P1 or a repeated point. P1's inputs are BBS-15's. `commitment_generators(api_id) = create_generators(2, "COM_DIS_" ‖ api_id)`. | `mm/bbs15-generators.lisp` | `np6-create-generators-vs-bbs15`, `np6-create-generators-refines-bbs15`, `np6-p1-generator-inputs-bbs15`, `np6-create-generators-inputs-bbs15`, `np6-ciphersuite-ids-bbs15`, `np6-commitment-generators`, `np6-commitment-generators-refine-bbs15` |
| MM-2 | For fixed `message_types`, equal scalar vectors mean equal messages, or an explicit `hash_to_scalar` collision at an OCTETS position. | `mm/messages.lisp` | `mm-2-binding`, `mm-2-difference-is-collision` |
| MM-3 | A SCALAR input outside [0, r−1] is rejected (never reduced). Every message is checked against the type at its original index. | `mm/messages.lisp`, `mm/interface.lisp` | `mm-3-noncanonical-scalar-rejected`, `mm-3-noncanonical-scalar-invalid`, `mm-3-never-reduces`, `mm-3-select-type-at-original-index`, `mm-3-subset-checked-at-original-index`, `mm-3-subset-scalars-are-selected-scalars`, `mm-3-sign-rejects-noncanonical-scalar`, `mm-3-verify-rejects-noncanonical-scalar`, `mm-3-proof-gen-rejects-noncanonical-scalar`, `mm-3-proof-verify-checks-original-index`, `mm-3-precompute-commitment-checks-original-index`, `mm-3-proof-verify-validates-all-types`, `mm-3-precompute-commitment-validates-all-types`, `mm-3-precompute-commitment-original-indexes` |
| MM-6 | The map is pointwise; MM-2 holds at each position. With CD-10, the extracted scalar at a committed position binds the message there. (Theorem names carry the prefix `np3`.) | `np/mapping.lisp` | `np3-pointwise`, `np3-position-binding`, `np3-extracted-position-binding` |
| MM-4 | Domain separation: the hash_to_scalar DSTs are pairwise distinct, and so are the generator inputs. The only equal DSTs are P1's and BBS-15's interface's, as in BBS-15. The lengths are within limits. The tables are tied to the DSTs the models use. | `etsi/domain-separation.lisp`, `etsi/dst-bridge.lisp`, `cd7/verify.lisp` | `mm4-hash-to-scalar-dsts-distinct`, `mm4-generator-inputs-distinct`, `mm4-all-dsts-coincidences`, `mm4-dst-lengths`, `mm4-generator-seed-lengths`; `bridge-ciphersuite-id`, `bridge-api-id`, `bridge-map-dst`, `bridge-h2s-dst`, `bridge-create-generators-dsts`, `bridge-commitment-generators`, `bridge-generator-inputs`, `cd7-proof-dst-is-mm4-entry` |
| CD-3 | Binding (ACL2 form): two different openings of one commitment give the discrete logarithm of Y_0 to the base Y_1. The binding holds for points (C1) and on `compute_commitments` (C2). | `cd3/binding.lisp` | `cd3-binding-single` (C1), `cd3-binding` (C2), `cd3-commitment-generators-facts`, `cd3-difference` |
| NP-2 | Privacy on the pseudocode. For every challenge, ProofInit and ProofFinalize map the accepted randomness 𝒰 bijectively onto a set S of proof tuples. S is defined from the public key's x, the challenge, the commitments and U only. `compute_commitments(m, ·)` is a bijection from the openings it accepts onto the non-identity commitment vectors. | `np/privacy.lisp` | `np2-privacy`, `np2-core-proof-gen`, `np2-commitments` (definitions `np2-proof-tuple`, `np2-accepted-p`, `np2-transcript-p`, `np2-psi`, `np2-bijection-at`, `np2-commitment-vector-p`, `np2-openings`) |
| NP-9 | Malicious-issuer provenance: CoreProofGen's checks give A ≠ Identity_G1, e ∈ [1, r−1], B ≠ Identity_G1, (x + e)·A = B for every x with W = BP2·x, and Y_1 ≠ Identity_G1. There is no hypothesis on the issuer. | `np/provenance.lisp` | `np9-provenance` |
| CD-5 | Proof encoding: `octets_to_proof` and `proof_to_octets` are mutually inverse, with the length formula and a unique parse. Added or removed octets are rejected unless their number is a multiple of S. | `etsi/proof-encoding.lisp`, `etsi/encoding.lisp` | `cd5-length`, `cd5-decode-encode`, `cd5-encode-decode`, `cd5-decode-valid`, `cd5-decode-count`, `cd5-decode-length`, `cd5-encode-injective`, `cd5-decode-injective`, `cd5-trailing-octets-not-same-proof`, `cd5-missing-octets-not-same-proof`, `cd5-trailing-octets-rejected`, `cd5-missing-octets-rejected` |
| CD-6 | The challenge input `serialize(c_arr) ‖ ctx` is injective in the statement, the first message and `ph`. | `etsi/challenge-input.lisp` | `cd6-decode-challenge-octets`, `cd6-challenge-octets-injective`, `cd6-decode-presentation-context`, `cd6-presentation-context-injective` |
| NP-4 | Presentation-context binding: VALID for one proof with two `ph`, two `header`s or two `PK`s (all else equal) gives an explicit hash collision. A proof is never VALID for two commitment vectors. | `np/context-binding.lisp` | `np4-ph-binding`, `np4-header-binding`, `np4-pk-binding`, `np4-commitments-binding` |
| CD-7 | The pseudocode: ProofVerify accepts iff its checks and the pairing check pass and the challenge is the hash of `c_octs`. The index bookkeeping is right. ProofGen and PrecomputeCommitment compute the same commitments. A proof has the shape of an honest transcript. | `cd7/recompute.lisp`, `cd7/indexes.lisp`, `cd7/verify.lisp`, `cd7/prover.lisp`, `cd7/proof-gen.lisp` | `cd7-proof-verify-accepts`, `cd7-verify-challenge-input`, `cd7-proof-dst-is-mm4-entry`, `cd7-disclosure-indexes-states`, `cd7-position-of-committed-index`, `cd7-expand-at-index`, `cd7-recompute-original-index-form`, `cd7-proof-gen-commitments`, `cd7-precompute-then-proof-gen`, `cd7-core-proof-gen-shape`, `cd7-proof-gen-is-core-proof-gen`, `cd7-mm-1b-proof-verify`, `cd7-mm-1b-proof-gen` |
| NP-5 | Identity values: A_bar, B_bar and D are the identity exactly when A = Identity_G1, B = A·e and B = Identity_G1 respectively. So ProofInit's identity check gives the same verdict for every r1, r2 in [1, r−1] and every other random scalar. | `np/identity-values.lisp` | `np5-identity-values`, `np5-proof-init-body-invalid` |
| CD-9 | Completeness: whenever Sign returns a signature, Verify returns VALID. Whenever ProofGen returns a proof, ProofVerify returns VALID on it, also with PrecomputeCommitment. | `cd9/sign-verify.lisp`, `cd9/proof-verify.lisp` | `cd9-a-sign-verify`, `cd9-b-proof-gen-verify`, `cd9-b-precompute-proof-gen-verify` (also `cd9-core-sign-verify`, `cd9-core-proof-gen-verify`) |
| CD-10 | Extraction: take two proofs that pass ProofVerify's checks and pairing check with the same first message and distinct challenges. Every commitment then opens to the extracted message vector. Also (A*, e) satisfies CoreVerify's equation, or e ≡ −x, or P1 + Q_1·domain + Σ H_i·m_i is the identity. | `cd10/extract.lisp`, `cd10/lemmas.lisp`, `cd10/extraction.lisp` | `cd10-extraction`, `cd10-commitments-open`, `cd10-proof-verify-is-checks-and-pairing`, `cd10-valid-same-init-res-same-challenge` |
| RP-1 | `range_bases` and `range_digits` (A.7.3.2): the bases sum to n, every combination of bits with the bases lies in [0, n], and `range_digits` writes every v in [0, n] as such a combination (INVALID for v < 0 or v > n). | `a7/range/bases.lisp` | `rp-1-bases`, `rp-1-bases-nth`, `rp-1-bases-small`, `rp-1-sums-in-range`, `rp-1-digits`, `rp-1-digits-above`, `rp-1-digits-negative`, `rp-1-bases-abort` |
| RP-2 | `range_proof_verify` (A.7.3.4) accepts exactly when its parse and sum checks pass, the generators succeed and the challenge is the hash of the `range_challenge` transcript with the recomputed first message. | `a7/range/acceptance.lisp`, `a7/range/model.lisp` | `rp-2-accepts`, `rp-2-challenge` (definitions `rp-verify-conditions`, `rp-checks-but-challenge`, `rp-binding-ok`) |
| RP-3 | Completeness: whenever `range_proof_gen` returns a proof, `range_proof_verify` accepts it, and the proof has 36 + 144·k(n) octets; whenever `DateRangeProve` returns a proof, `DateRangeVerify` returns `params`; the cases in which `DateRangeProve` refuses. | `a7/range/completeness.lisp` | `rp-3-completeness`, `rp-3-length`, `rp-3-date-completeness`, `rp-3-date-refusals`; witness `rp-3-date-proves` |
| RP-4 | Extraction without wraparound: two proofs that pass every check of `range_proof_verify` but the challenge comparison, with the same digit commitments and first messages and different challenges, open every digit commitment to a bit and C′ to a value v in [0, n], or give the discrete logarithm of Y_0 to the base Y_1. With D = C′ + Y_0·lo and lo + n < r, every other opening of D is lo + v or gives that logarithm. | `a7/range/extraction.lisp`, `a7/range/honest.lisp` | `rp-4-extraction`, `rp-4-no-wrap`, `rp-4-same-challenge`, `rp-4-core`; witnesses `rp-4-witness`, `rp-4-witness-both-bits`, `rp-4-no-wrap-witness`, `rp-4-core-witness` |
| RP-5 | Privacy: for a fixed challenge, the randomness of `range_proof_gen` maps one-to-one onto a set of digit commitments and responses defined from C′ and n only. | `a7/range/privacy.lisp` | `rp-5-privacy`, `rp-5-gen` |
| RP-6 | The range proof encoding (A.7.3.6) and the parse of A.7.3.4 are mutually inverse, with length 36 + 144k; the parse accepts exactly the encodings of valid tuples; the output of `range_proof_gen` is the encoding of its tuple. | `a7/range/encoding.lisp` | `rp-6-parse-encode`, `rp-6-encode-parse`, `rp-6-parse-valid-tuple`, `rp-6-parse-injective`, `rp-6-gen-encoding`, `rp-6-gen-parse` |
| RP-7 | Challenge binding: the input of `range_challenge` is injective in the plugin index, the attribute name, `params`, SHA256(env), the nonce, the bounds, D, the digit commitments and the first messages; a proof accepted for two different bindings gives a collision of SHA-256 or of `hash_to_scalar`. The date instance's identifiers are distinct and within their limits. | `a7/range/binding.lisp` | `rp-7-transcript-injective`, `rp-7-acceptance-binding`, `rp-7-date-dsts` |
| DR-1 | Dates (A.7.3.7.2): `pack_date` is strictly increasing and injective; `date_from_yyyymmdd`, `date_from_iso` and `DatePackedEncode` accept exactly the dates of the calendar from 1900 that fit; comparing packed values compares dates. | `a7/date/dates.lisp`, `a7/date/encode.lisp` | `dr-1-pack-order`, `dr-1-pack-strictly-increasing`, `dr-1-pack-injective`, `dr-1-pack-range`, `dr-1-from-yyyymmdd-exact`, `dr-1-from-yyyymmdd-invalid`, `dr-1-from-iso-exact`, `dr-1-date-packed-encode`, `dr-1-clamp`, `dr-1-examples`, `dr-1-largest-17`, `dr-1-largest-16` |
| DR-2 | Parameters and bounds (A.7.3.7.3, A.7.3.7.5): `decode_date_params` accepts exactly the canonical encodings; `date_range_setup` accepts exactly valid bounds with lo < hi for a date attribute, and then 0 ≤ lo < hi ≤ 2^bits − 1 < 2^32 < r; `DateRangeCheckRequest` is VALID exactly then; Table A.7.3.7.3-1. | `a7/date/params.lisp`, `a7/date/plugin.lisp` | `dr-2-decode-params-exact`, `dr-2-decode-canonical`, `dr-2-setup-accepts`, `dr-2-setup-when`, `dr-2-setup-range`, `dr-2-setup-of-encode`, `dr-2-check-request-exact`, `dr-2-ge-only-k`, `dr-2-table` |
| DR-AGE | Age checks: with le = today minus N years, the committed date is at most hi exactly when the subject is at least N years old; with ge the day after, at least lo exactly when younger; a 29 February birthday falls on 1 March in common years. | `a7/date/age.lisp` | `dr-age-at-least`, `dr-age-younger`, `dr-age-calendar-at-least`, `dr-age-calendar-younger` |
| EV-2 | Envelope binding: `Tr` and the encodings of the schema, the credential header, the request context, the credential statement and env are injective; the verifier's env with the plugin index fixes the plugin entry, its view (credential, attribute, indexes, commitments) and the bounds; equal range-proof challenge inputs give equal SHA256(env). | `a7/envelope/codec.lisp`, `a7/envelope/injective.lisp`, `a7/envelope/binding.lisp` | `ev-2-tr-injective`, `ev-2-schema`, `ev-2-schema-consequences`, `ev-2-schema-exact`, `ev-2-header`, `ev-2-request-context`, `ev-2-request-context-defined`, `ev-2-env`, `ev-2-cstmt`, `ev-2-verifier-env-binds-entry`, `ev-2-range-env-digest` |
| EV-3 | Disclosure states and plugin views: a message is COMMIT exactly when a plugin entry names its attribute, DISCLOSE exactly when the request discloses it, and HIDE otherwise; `message_indexes` agrees with `disclosure_indexes`; the view of each entry holds the commitments at its message indexes, the same on the prover's and the verifier's side. | `a7/envelope/views.lisp` | `ev-3-disclosure-state`, `ev-3-indexes-are-disclosure-indexes`, `ev-3-indexes-valid`, `ev-3-plugin-view`, `ev-3-honest-view`, `ev-3-honest-view-is-verifier-view` |
| EV-C | Envelope completeness: whatever the randomness, whenever `present` returns a presentation (date-range provers), `verify_presentation` accepts it and returns the disclosed values and `params` for every entry. For any plugins whose provers return octet strings that their verifiers accept (`sock-other-complete-p`), whenever `present` returns a presentation, `verify_presentation` accepts it and returns the disclosed values, if the verifier's `check_request` accepts the request and every `plugin_id` is an octet string. | `a7/envelope/completeness.lisp`, `a7/envelope/present-parse.lisp`, `a7/envelope/honest.lisp`, `a7/socket/ev-c-generic.lisp` | `ev-c-completeness` (also `ev-c-present-facts`, `ev-parse-encode-presentation`, `ev-bbs-proof-valid`); `sock-4-ev-c-generic` |
| DR-TOP | End to end: if `verify_presentation` accepts a presentation with a date-range entry, then, given two BBS proofs and two range proofs as joint extraction would provide (hypothesis A3b), (A) CD-10's alternatives hold (a BBS-15 signature on the extracted messages, e ≡ −x, or a relation among the generators), and (B) the committed date lies in [lo, hi] or a discrete logarithm of Y_0 to the base Y_1 is computed. For a credential from `issue`, the attribute is the ISO text of a real date between `ge` and `le`, or a logarithm is computed. For the two entries of A.7.3.7.6, t lies in the validity period, or a logarithm is computed. | `a7/date/top.lisp`, `cd10/extract.lisp`, `cd10/extraction.lisp`; witnesses `a7/date/top-witness.lisp`, `cd10/witness.lisp`, `a7/date/top-witness-present.lisp` | `dr-top`, `dr-top-calendar`, `dr-top-validity`, `dr-top-validity-calendar` (hypothesis `a3b-transcript-pairs-p`, `a7/envelope/verifier.lisp`; `cd10-alternatives`, `cd10-extraction-alternatives`); witnesses `dr-top-witness-range`, `dr-top-witness-range-setup`, `dr-top-witness-range-k2`, `dr-top-witness-range-k1`, `cd10-witness`, `cd10-rewound-pair`, `cd10-second-challenge-good`, `dr-top-witness-pairs`, `dr-top-witness-present`, `dr-top-witness`, `dr-top-witness-age`, `dr-top-witness-k1` |
| JX | Joint extraction in the random-oracle model, for the BBS proof and the k range proofs of one presentation (m = 1 + k Fiat–Shamir proofs under one random oracle, a prover with at most q queries, accepted with probability ε, challenge space of size N): with probability at least ε − (q+m)/N the extractor returns an output that passes the rest of `verify_presentation` with a transcript pair for every proof, and it runs the prover at most 1 + q + m times on average. This bound (`lean/star-sharp/`) uses that no two proofs of a presentation share a hash input: the range statement carries its entry (`RangeStmtEntryInj`, matched with RP-7) and the BBS and range inputs are tagged apart (MM-4). The extractor, its soundness and the weaker bound ε − m(q+m)/N with 1 + m(q+m) runs, which needs no such hypothesis, are in `lean/star/`. The pairs are DR-TOP's hypothesis A3b for every entry, with one shared BBS pair; for k = 2 they are both A3b hypotheses of `dr-top-validity`. Linked to the ACL2 statements by matching the statements (`lean/star/README.md`, "Correspondence"). Annex NOTE 3 (the algebraic group model): `lean/agm/`, `annexConcrete`. | `lean/star-sharp/`: `StarSharp/Instance/Annex.lean`, `StarSharp/Main.lean`, `StarSharp/Table.lean`, `StarSharp/Bridge.lean`; `lean/star/`: `Star/Instance/Annex.lean`, `Star/Main.lean`, `Star/Cost.lean`, `Star/Sound.lean`, `Star/Table/Star.lean`, `Star/PosRun/Faithful.lean` | sharp: `annexStarExtractionSharp`, `annexStarExtractorCostSharp`, `annexHashMult`, generic `starExtractionSharp`, `starExtractorCostSharp`, `starTableSharp`; original: `annexStarExtraction`, `annexStarExtractorCost`, `annexStarExtractorSound`, `annexStarPairs_iff`, `annexEntryPairs`, `annexValidityPairs`, generic `starExtraction`, `starExtractorCost`, `starExtractorSound`, `starTable`, `posRunFaithful` |
| SOCK-1 | Completeness with plugins, conditional: if each proof's prover aborts with probability at most δ_i for every oracle function and the presentation assembles for every tuple of proofs the provers can return, an honest presentation of a valid credential is accepted with probability at least 1 − Σδ_i; also with plugins of several rounds. | `lean/socket/`: `Socket/Proofs/S1.lean`, `Socket/Proofs/Tree/S1Tree.lean` | `s1`, `s1Tree` |
| SOCK-2 | Joint extraction with pair-slot plugins: ε − d(q+m)ℓ/N, at most 1 + d(q+m)ℓ runs on average, a compatible transcript pair of each proof; with the core's and the plugins' soundness and the wiring, the case split of the joint conclusion. | `lean/socket/`: `Socket/Proofs/Extraction.lean`, `Socket/Proofs/S2.lean` | `socketExtraction`, `s2Pair` |
| SOCK-2T | As SOCK-2 for plugins whose proofs are one-round transcript trees, with the named extractor `treeAlg`: loss (q+M)Σ_t (k_t−1)ℓ_t/N, at most 1 + (q+M)Σ_t (k_t−1)ℓ_t runs; every output is right. | `lean/socket/`: `Socket/Proofs/Tree1/Theorem.lean`, `Socket/Proofs/Tree1/S2.lean` | `xtOneRound`, `treeAlgSound`, `s2TreeOneRound` |
| SOCK-U | Unforgeability with issuance before the request nonce, in the two-phase game: q₁Σν_i/\|Nonce\| + d(q₂+m)ℓ/N plus the advantages of the named reductions `rForge`, `rKey`, `rRel`, `rColl` and `rBrk`. | `lean/socket/`: `Socket/Proofs/Unforge/Theorem.lean` | `unforge` |
| SOCK-UT | As SOCK-U for one-round transcript-tree plugins. | `lean/socket/`: `Socket/Proofs/UnforgeT/Theorem.lean` | `unforgeTreeOneRound` |
| SOCK-3 | Unlinkability against a malicious, colluding issuer (oracle form): q_p Σ_i b_i(2q + q_p Q_p), given equal public-data distributions for admissible pairs; also with plugins of several rounds. | `lean/socket/`: `Socket/Proofs/S3/Theorem.lean`, `Socket/Proofs/Priv/Stat.lean`, `Socket/Proofs/Tree/StatTree.lean` | `s3`, `s3Tree`, `privOfChallenge`, `privOfChallengeTree` |
| SOCK-4 | Simulation zero knowledge with an honest issuer and a programmed random oracle, from each proof's HVZK simulator and an exact simulation of the public data; also with plugins of several rounds. | `lean/socket/`: `Socket/Proofs/ZK/Theorem.lean`, `Socket/Proofs/ZKT/Theorem.lean` | `s3Prime`, `s3PrimeTree` |
| SOCK-P | The premises of the socket statements on the pseudocode, for date range and any plugin that meets the constraints of rules a) to f) of clause A.7.1.9: the nonce binding of the BBS proof, a plugin's challenge input fixing its statement, distinct challenge inputs of the proofs and of the rounds, the disclosed values, the lengths of the domain, and the stored handler output. | `a7/socket/plugin.lisp`, `a7/socket/premises.lisp` | `sock-3-ph-binds-nonce`, `sock-3-core-input-binds-nonce`, `sock-1-plugin-input-binds-statement`, `sock-2-core-plugin-distinct`, `sock-2-plugin-entries-distinct`, `sock-2-date-is-sock-plugin`, `sock-4-disclosed-ok`, `sock-4-dom-ok`, `sock-4-iss-link`, `sock-5-round-inputs-joint-injective` |

## Assumptions

No assumption is an axiom. The books take the following as hypotheses or as constraints of
abstract functions (`encapsulate`):

- The curve model (`curve/model.lisp`) has these constraints:
  - G1 and G2 are Z_r-modules (abelian group laws and module laws for P·s), of prime order r.
  - BP2 ≠ Identity_G2.
  - GT is an abelian group.
  - The pairing is bilinear and nondegenerate at BP2.
  - Each point encoding is an encoder with a left-inverse decoder, and the subgroup checks
    return VALID exactly on points.
  - G1 and G2 are cyclic, through constrained functions `dlog1` and `dlog2` with
    `G·dlog1(P) = P` and `BP2·dlog2(W) = W`.

  The constraints are consistent: the local witness is Z_r for all three groups, with
  h(a, b) = a·b mod r.
- `hash_to_curve_g1` is abstract: it returns a point of G1 (`mm/group.lisp`).
- `expand_message_xmd` and `hash_to_scalar` are concrete, on the SHA-256 of the ACL2
  community books (`kestrel/crypto/sha-2/sha-256`).

### Hypotheses of the clause A.7 statements

- Assumptions: only G-1 and its cyclic extension (RP-5 uses `dlog1`; DR-TOP writes the secret
  key as `dlog2` of the public key). No property of a hash function is assumed: RP-7 states
  collisions as conclusions, and EV-2 concludes equal SHA-256 digests of env.
- DR-TOP takes one assumption as a named hypothesis, A3b: `a3b-transcript-pairs-p`
  (`a7/envelope/verifier.lisp`). It asks for two BBS proofs for credential k's ProofVerify
  inputs that pass CD-10's hypotheses, and two range proofs for entry p's statement that pass
  RP-4's hypotheses. These are the transcripts that joint extraction of the Fiat–Shamir proofs
  of one presentation would provide (open point b) of A.9.5). Nothing about the extracted
  values is assumed.
- Representation and type hypotheses give the inputs the types the text gives them, for
  example typed requests and credential statements (`a7-request-typed-p`, `ev-cstmt-args-p`),
  schemas in tuple normal form (`a7-schema-typed-p`), commitments that are points
  (`a7-parsed-points-p`, discharged for `parse_presentation` by `ev-parsed-points-of-parse`),
  natural credential positions (`ev-positions-natp`), an octet-string attribute value
  (`dr-top-calendar`) and a reference date t that is a date (`dr-top-validity`). A.7.3.7.6 b)
  requires both validity entries to name the same credential; no procedure checks this, so
  `dr-top-validity` takes it as a hypothesis.
- Witnesses show that the hypotheses can be met. Honest range proofs at two challenges meet
  RP-4's (`rp-4-witness`, `dr-top-witness-range`). ProofGen's proof and the same prover
  rewound to an explicit second challenge meet CD-10's (`cd10-witness`). The presentation's
  own proofs and their rewound twins meet A3b (`dr-top-witness-pairs`). On a concrete instance
  (one credential with a date attribute, one date-range entry), `present` returns a
  presentation and every hypothesis of `dr-top` holds (`dr-top-witness`, `dr-top-witness-age`,
  `dr-top-witness-k1`). These instance theorems assume (P): `bbs_proof` returns a proof once
  (ProofGen's success depends on hash values of abstract point encodings and on the abstract
  pairing, which the curve model cannot decide). So DR-TOP's hypotheses are jointly
  satisfiable whenever the honest BBS prover succeeds once.
- The date-range books model `date-range/1` and `date-packed`. The pseudonym books extend the
  verifier with the `pseudonym/1` entry and give its separate extraction result, `pm-top`.
  The device-binding verifier of A.7.2 remains outside these instances.

## Scope

- Only the SHA-256 ciphersuite is modelled. SHAKE-256 is not.
- BLS12-381 arithmetic and point decoding are abstract: the theorems hold for every
  interpretation of the curve model, BLS12-381 included.
- Joint extraction of the Fiat–Shamir proofs of one presentation (A3b, DR-TOP's named
  hypothesis) is proved in Lean (JX, `lean/star/` and `lean/star-sharp/`) on an abstract model,
  linked to the ACL2 statements by matching the statements. In the algebraic group model,
  straight-line extraction for the same proofs is proved in `lean/agm/` (annex NOTE 3).
- The socket statements (SOCK, `lean/socket/`) are conditional bounds on an abstract model, for
  plugins whose properties are hypotheses. Their premises for the profile that are not proved
  are listed in clause A.9.5 of the annex. The general multi-round extraction and unforgeability
  proofs are included in this release.
- These steps are left on paper:
  - The zero-knowledge part of Fiat–Shamir (the step from the honest-verifier statements to the
    non-interactive proof) for the profile; on the abstract model it is SOCK-4.
  - For NP-2, the step "uniform randomness on 𝒰 gives the uniform distribution on S"; for
    RP-5, the same step for the range proof.

## Running the check

### ACL2

`check.sh` scans the sources for proof escape hatches: `skip-proofs`, `defaxiom`, `defttag`,
`set-ld-skip-proofsp`, program mode, `set-guard-checking` and `defattach`. It copies the
sources into a new temporary directory, which holds no certificate. It certifies every book
there with `cert.pl` of the community books. It then includes all books, certified, in one
ACL2 session.

Requirements:

- ACL2 8.7 at commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204` of
  https://github.com/acl2/acl2, with the community books from the same commit. If some books
  that the package includes are not yet certified, `cert.pl` certifies them in that tree.
- SBCL (the proofs were checked with SBCL 2.2.9).

The script refuses to run unless `saved_acl2` is ACL2 Version 8.7. If `ACL2_DIR` is a git
checkout, it prints the commit.

    ./check.sh                                  # ACL2_DIR defaults to ~/acl2, JOBS to 2
    ACL2_DIR=/path/to/acl2 JOBS=2 ./check.sh

With JOBS=2 the check takes about 4 GB of memory and about six minutes. Set `KEEP=1` to keep
the temporary directory with its logs; it is also kept when a step fails.

### Lean

Each Lean folder is its own Lake project with its own pins (`lean-toolchain`,
`lake-manifest.json`); see its README, section "Build and check". With elan installed, in
`lean/star/` (likewise `lean/star-sharp/` with `scripts/check-star-sharp.sh`, `lean/agm/` with
`scripts/check-agm.sh`, both of which require `../star`, `lean/socket/` with
`scripts/check-socket.sh`, which requires `../star` and `../star-sharp`, and `lean/jx/` with `./check-jx.sh`):

    lake exe cache get                          # Mathlib build cache
    FRESH=1 scripts/check-star.sh               # exit 0: every top theorem proved

The gate checks the file headers and sizes, scans for `sorry`, `admit`, `axiom`,
`native_decide` and other escape hatches, builds each module separately with a time limit, and
checks that every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Licence

Copyright (c) 2026 The SIROS Foundation. Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE. Files adapted from VCV-io are listed in `lean/jx/NOTICE`,
`lean/star/NOTICE`, `lean/star-sharp/NOTICE` and `lean/agm/NOTICE`.
