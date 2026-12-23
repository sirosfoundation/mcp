"""An example consumer of the logical cases, using only the Python standard library.

This is test code. It reads no answers and is outside the proof dependencies.
"""
import json
import sys


def positions(n, row):
    return len(set(row)) == len(row) and all(0 <= i < n for i in row)


def answer(kind, x):
    if kind == "wiring":
        n, d, j, picks = (x[t] for t in ("length", "disclosed", "committed", "picks"))
        if not positions(n, d) or not positions(n, j) or set(d).intersection(j):
            return None
        if not all(positions(len(j), row) for row in picks):
            return None
        return [[j[i] for i in row] for row in picks]
    if kind == "window":
        value = x["record"][x["committed"][x["slot"]]]
        return x["lo"] <= value <= x["hi"]
    if kind == "polynomial":
        scalar = 0
        for coefficient in reversed(x["coefficients"]):
            scalar = (scalar * int(x["scope"]) + int(coefficient)) % int(x["modulus"])
        return str(scalar)
    raise ValueError(f"Unknown kind {kind!r}")


if __name__ == "__main__":
    for raw in sys.stdin:
        case = json.loads(raw)
        if set(case) != {"id", "kind", "input"}:
            raise ValueError("Use the input stream without expected outputs")
        result = answer(case["kind"], case["input"])
        print(json.dumps({"id": case["id"], "result": result}))
