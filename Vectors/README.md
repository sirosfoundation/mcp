# Test the inputs to a presentation

Use this directory to test an implementation's index handling, interval check and polynomial arithmetic. The mathematical operations live in [Applications/Vectors](../Applications/Vectors). The command line readers live here. Use synthetic data only. The example labels stand for values or commitments and are echoed in the output.

## Try a shared position

A signed vector has six entries. The committed signed positions are 1 and 2. DATE uses commitment slot 0. The polynomial pseudonym uses slots 1 and 0, in that order. All indices start at zero.

Run from the root with the pinned Lean environment. A full `lake build` also builds these modules.

```sh
lake build +Applications.Vectors.Selection +Applications.Vectors.Fixtures +Applications.Vectors.Polynomial
lake env lean --run Vectors/Select.lean <<'JSON'
{"id":"overlap","input":{"length":6,"disclosed":[0],"committed":[1,2],"picks":[[0],[1,0]],"record":["m0","m1","m2","m3","m4","m5"],"commitments":["C1","C2"]}}
JSON
```

Expected output

```json
{"id":"overlap","result":{"commitments":[["C1"],["C2","C1"]],"messages":[["m1"],["m2","m1"]],"positions":[[1],[2,1]]}}
```

DATE and the second polynomial coefficient must use the same commitment. Sorting the selected indices would change the polynomial. Indexing the record directly with `picks` would silently select a disclosed message.

## Use your own inputs

[Select.lean](Select.lean) reads one JSON object per line. Each object has a string `id` and an `input` object. The latter has six fields.

| Field | Meaning |
|---|---|
| `length` | Number of signed positions |
| `disclosed` | Signed positions disclosed in the presentation |
| `committed` | Ordered signed positions, one per commitment slot |
| `picks` | One ordered list of **slot** indices per predicate |
| `record` | One synthetic string label per signed position |
| `commitments` | One synthetic string label per commitment slot |

Use nonnegative integer indices. Within each list the indices must be distinct. Disclosed and committed positions must be disjoint. Different predicates may share slots. Label equality has no effect on index validity. The profile is responsible for constraining the dimensions, public inputs and permitted predicates.

A well-formed JSON input with an invalid selection or a wrong label count yields `"result":null`. A malformed input such as a missing required field stops the driver with an error. For a valid layout the output contains ordered matrices of signed positions, record values and commitment labels. This developer input format has no claim to a canonical or deployed encoding.

## Check another implementation

The fixed [suite](cases.jsonl) is available without Lean. A build lets you regenerate the answers from [Run.lean](Run.lean) and compare those answers with your own implementation.

```sh
lake env bash Vectors/check.sh
lake env bash Vectors/check-selection.sh
```

For the first suite, replace the middle command below with your program. It receives JSON lines containing only `id`, `kind` and `input`. Emit exactly one object with `id` and `result` per line in the original order.

```sh
tmp=$(mktemp -d)
lake env lean --run Vectors/Run.lean --inputs > "$tmp/questions"
python3 Vectors/reference.py < "$tmp/questions" > "$tmp/replies"
lake env lean --run Vectors/Run.lean --check "$tmp/replies"
```

For testing your selection code over varied records, use the same convention as `Select.lean`. The middle command below can be replaced by your own implementation.

```sh
python3 Vectors/selection.py inputs > "$tmp/layouts"
lake env lean --run Vectors/Select.lean < "$tmp/layouts" > "$tmp/selections"
python3 Vectors/selection.py compare "$tmp/selections"
```

The [second checker](selection.py) first pairs each commitment with its signed position and value, then reads the requested rows from that list. Lean uses two different lookups. The 2,303 tests include 19 individual cases and all 2,284 members of the small domain in the generator. That domain uses three signed positions, every ordered tuple of distinct committed positions, zero or one disclosure, one unary and one binary selection, and the first out-of-range slot. Correctly rejected layouts account for 2,139 tests. The other 164 have structured results.

## What the proof covers

| Fixed cases | Return value and link to Lean |
|---|---|
| 12 layouts | Five ordered position matrices and seven invalid layouts. [Wiring](../Applications/Vectors/Wiring.lean) checks the structure in [Request](../Spec/Predicate/Family.lean). [Fixtures](../Applications/Vectors/Fixtures.lean) ties the lists to concrete position maps. |
| 4 record and interval pairs | Inclusive lower and upper limits on the value at `record[committed[slot]]`. The [eligibility example](../Lib/DeviceBinding/SharpEligibilityRanges.lean) uses signed position 3 through slot 1. `eligible_iff` and `four_cells` identify which record fits each window. |
| 5 polynomial evaluations | The scalar `(a + b · scope) mod r`. Every field input and answer is a decimal **string**. [The scalar theorem](../Applications/Vectors/Polynomial.lean) relates this computation to `Pseudonym.polynomialValue` with two coefficients. Order, wraparound, zero scope and zero result are tested. |

[Selection](../Applications/Vectors/Selection.lean) proves three further facts. `realizable` characterizes exactly the structural part of a typed request. `fetch_inputs` proves that both lookups agree with the signed values and selected commitments for any typed request. Given a valid claim, `feeds` connects the returned row to the actual predicate applied to that row. These facts apply before serialization.

The principal DATE and pseudonym example uses distinct positions. The overlap and permuted layouts are separate tests. In `sameInputs`, the BBS comparison assumes `SameConfig`, the disclosure list is taken from PS, and the keyed comparison uses the specified layout and polynomial positions. The examples do not equate issuer contexts, digests or verifier policies.

The JSON readers, independent Python implementations and the suite comparisons are tested software. The Lean proofs concern the underlying mathematical functions. An interval pass alone gives no authentication, a zero scalar may be excluded by a profile, and the suite supplies no signature, point multiplication, proof transcript, oracle programming or wire-level conformance test.
