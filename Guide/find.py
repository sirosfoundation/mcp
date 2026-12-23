# SPDX-License-Identifier: Apache-2.0
"""Look up a paper reference or reuse cell using checked local tables."""
from argparse import ArgumentParser
import csv
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "Evidence" / "Composition"


def rows(file):
    with file.open(encoding="utf-8") as f:
        yield from csv.DictReader(f, delimiter="\t")


def references(args):
    targets = {(r["file"], r["line"]): r for r in rows(DATA / "Citations.tsv")}
    for row in rows(DATA / "Links.tsv"):
        if args.section and args.section.upper() != row["section"]:
            continue
        target = targets[row["file"], row["line"]]
        text = f'{row["section"]}  {row["tex"]}:{row["tex_line"]}  {row["file"]}:{row["line"]}'
        text += "  " + ("audit script" if target["kind"] == "script" else target["declaration"])
        if target["kind"] == "inside":
            text += f' (inside lines {target["start"]}–{target["end"]})'
        if args.query.casefold() in text.casefold():
            yield text


def cell(args):
    change, prop = args.cell
    def select(file):
        row, = [r for r in rows(file) if r["change"] == change and r["property"] == prop]
        return row
    try:
        frozen = select(ROOT / "Evidence" / "Matrix.tsv")
        new = select(DATA / "Matrix.tsv")
    except ValueError:
        return
    if frozen["theorem"] != new["prior"] or frozen["id"] != new["id"]:
        raise ValueError("Inconsistent matrix")
    owners = {(r["endpoint"], r["theorem"]): r["module"]
              for r in rows(DATA / "Dependencies.tsv") if r["body_path"] == "true"}
    owner = owners[new["endpoint"], new["generic_step"]]
    endpoint_file = "Composition" if change == "compose" else "Reuse"
    yield f'{change} / {prop}  {new["id"]}  {new["route"]}'
    yield f'Allowance   {frozen["allowance"]}'
    yield f'Conditions  {frozen["conditions"]}'
    yield f'Paper       {frozen["alias"]}'
    yield f'Original    {new["prior"]}'
    yield f'Current     {new["endpoint"]}  Bridges/{endpoint_file}/Endpoints.lean'
    yield f'Used rule   {new["generic_step"]}  {owner.replace(".", "/")}.lean'


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("query", nargs="?", default="", help="text in a link, path or declaration")
    cli.add_argument("--section", help="IV, V, VI, VII, VIII or A through E")
    cli.add_argument("--cell", nargs=2, metavar=("CHANGE", "PROPERTY"),
                     help="compose, add, replaceCore, replacePredicate or remove followed by "
                          "completeness, knowledge, issuance or privacy")
    args = cli.parse_args()
    if args.cell and (args.query or args.section):
        cli.error("--cell is a separate lookup")
    count = 0
    for result in (cell(args) if args.cell else references(args)):
        print(result)
        count += 1
    if not count:
        cli.error("No match in the checked index")
