# SPDX-License-Identifier: Apache-2.0
"""Generate and cross-check public examples of the two lookups in a request."""
from itertools import permutations, product, zip_longest
import json
from pathlib import Path
import sys


def fixture(label, n, disclosed, committed, picks):
    return {"id": label, "input": {
        "length": n, "disclosed": list(disclosed), "committed": list(committed),
        "picks": [list(x) for x in picks],
        "record": [f"m{i}" for i in range(n)],
        "commitments": [f"C{i}" for i in range(len(committed))],
    }}


def examples():
    # Keep these in the same order as the first group in the fixed suite.
    for raw in Path(__file__).with_name("cases.jsonl").read_text().splitlines():
        case = json.loads(raw)
        if case["kind"] == "wiring":
            yield fixture(case["id"], case["input"]["length"], case["input"]["disclosed"],
                          case["input"]["committed"], case["input"]["picks"])
    for key in ("record", "commitments"):
        for delta in (-1, 1):
            case = fixture(f"length-{key}-{delta:+d}", 3, [0], [1, 2], [[0], [1, 0]])
            labels = case["input"][key]
            if delta < 0:
                labels.pop()
            else:
                labels.append("extra")
            yield case
    yield fixture("empty", 0, [], [], [])
    yield fixture("zero-width", 2, [1], [0], [[], [0]])
    case = fixture("same-label", 2, [], [1, 0], [[0], [0, 1]])
    case["input"]["record"] = ["x", "x"]
    case["input"]["commitments"] = ["y", "y"]
    yield case
    # Exhaustive on this domain only. All signed orders of width 0..3
    # in a three-message vector, any single disclosed index or none,
    # one unary and one binary selection, including index n out of range.
    serial = 0
    for n in range(4):
        for j in permutations(range(3), n):
            for d in ([], [0], [1], [2]):
                for i, a, b in product(range(n + 1), repeat=3):
                    yield fixture(f"small-{serial}", 3, d, j, [[i], [a, b]])
                    serial += 1


def evaluate(case):
    # Zip the signed values to commitment labels *before* selecting.
    x = case["input"]
    m, v = x["record"], x["commitments"]
    d, j, requests = x["disclosed"], x["committed"], x["picks"]
    if len(m) != x["length"] or len(j) != len(v):
        return None
    if len(set(d + j)) != len(d) + len(j) or not set(d + j) <= set(range(len(m))):
        return None
    slots = [(p, m[p], point) for p, point in zip(j, v)]
    names = ["positions", "messages", "commitments"]
    result = {name: [] for name in names}
    for row in requests:
        if len(set(row)) != len(row) or not set(row) <= set(range(len(slots))):
            return None
        for column, name in enumerate(names):
            result[name].append([slots[i][column] for i in row])
    return result


def answers():
    for case in examples():
        yield {"id": case["id"], "result": evaluate(case)}


def compare(path):
    count = valid = 0
    with open(path, encoding="utf-8") as file:
        for i, (want, got) in enumerate(zip_longest(answers(), file), 1):
            if want is None or got is None:
                sys.exit(f"Wrong number of answers at row {i}")
            if json.dumps(want, sort_keys=True) != json.dumps(json.loads(got), sort_keys=True):
                sys.exit(f"Mismatch at row {i}, expected {want!r}")
            count += 1
            valid += int(want["result"] is not None)
    print(f"PASS {count} selections, {valid} structured outputs and {count - valid} rejections")


if __name__ == "__main__":
    if sys.argv[1:] == ["inputs"]:
        for item in examples():
            print(json.dumps(item, separators=(",", ":")))
    elif len(sys.argv) == 3 and sys.argv[1] == "compare":
        compare(sys.argv[2])
    else:
        sys.exit("Use inputs or compare FILE")
