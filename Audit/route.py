"""Check evidence from the type and value dependencies of the installed declarations."""
from hashlib import sha256
from pathlib import Path
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


def closure(root, edges):
    seen = {root}
    todo = [root]
    while todo:
        for x in edges[todo.pop()]:
            if x not in seen:
                todo.append(x)
                seen.add(x)
    return seen


def names(xs):
    return {"CredProofs." + n for n in xs.split()}


def module_path(m):
    return Path(m.replace(".", "/") + ".lean")


def check_controls(root, old, edges, values, forbidden, needed):
    def validate(g, v):
        require(old in v[root], "no earlier DATE proof call")
        require(needed <= v[root], "no projection")
        all_names = closure(root, g)
        require(not (forbidden & all_names), "separate wider proof")
        rest = closure(root, {**g, root: g[root] - {old}})
        require(not (rest & paid), "extra issuer reduction")
        require(increment <= rest, "increment missing")
        require(paid <= all_names, "lost original reduction")
        return all_names, rest

    complete, remainder = validate(edges, values)
    tests = [
        (edges, {**values, root: values[root] - {old}}, "no earlier DATE proof call"),
        (edges, {**values, root: values[root] - needed}, "no projection"),
        ({**edges, root: edges[root] | {"CredProofs.Applied.EntryCost.bound"}}, values,
         "extra issuer reduction"),
        ({**edges, root: edges[root] | {"CredProofs.Security.Concrete.PublicSlots.complete"}},
         values, "separate wider proof"),
        ({**edges, root: edges[root] - {"CredProofs.Applied.OverlapReuse.fromDate"}},
         values, "increment missing")]
    for graph, val, reason in tests:
        try:
            validate(graph, val)
        except ValueError as ex:
            require(str(ex) == reason, "wrong control " + str(ex))
        else:
            raise ValueError("missed control " + reason)
    return complete, remainder


scan = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/review/Route.tsv")
decl, modules, totals = {}, set(), ()
for line in scan.read_text().splitlines():
    a = line.split("\t")
    if a[0] == "DECL":
        _, m, k, n, start, end, *deps = a
        require(n not in decl, n)
        decl[n] = m, k, int(start), int(end), sorted(deps)
    elif a[0] == "MODULE":
        modules.add(a[1])
    elif a[0] == "TOTAL":
        totals = tuple(map(int, a[1:]))
    elif line:
        raise ValueError(line[:130])
manifest = Path("Evidence/RouteInputs.sha256").read_bytes()
require(sha256(manifest).hexdigest() == "6e97d3159eadefb11dd329ce21f98312b098e9b0c7f6050dfba9435a57792b4f",
        "route source inventory")
for line in manifest.decode().splitlines():
    digest, filename = line.split("  ")
    require(sha256(Path(filename).read_bytes()).hexdigest() == digest, filename)
is_scoped = not Path("CredProofs/Model/Service.lean").exists()
expected = (144, 3010, 3025) if is_scoped else (156, 3580, 3597)
if sys.argv[2:] == ["--integrated"]:
    require(is_scoped, "reserved modules present")
    expected = (422, 7385, 7466)
elif sys.argv[2:]:
    raise ValueError("unexpected options")
require(totals == expected and totals[:2] == (len(modules), len(decl)), "import inventory")
deps = {n: {x[1:] for x in row[4]} for n, row in decl.items()}
values = {n: {x[1:] for x in row[4] if x.startswith("v")} for n, row in decl.items()}
require(all(xs <= decl.keys() for xs in deps.values()), "unknown edge")
own = {n for n, r in decl.items() if r[0].startswith(("CredProofs.Applied.Route", "CredProofs.Applied.OverlapReuse"))}
require(len(own) == 202 and len({decl[n][0] for n in own}) == 10, "new inventory")
require(sum(decl[n][1] == "thm" for n in own) == 57, "new theorem inventory")
paid = names("""Applied.EntryCost.bound Applied.EntryCost.publicCase Applied.Recovery.entries
    Applied.SignedEntries.publicCase Theory.Oracle.Partners.replay""")
increment = names("""Applied.OverlapReuse.fromDate Applied.OverlapReuse.reuse
    Applied.RouteB.loggedTransfer Applied.RouteB.inclusion
    Applied.RouteB.transfer Applied.RouteB.promote
    Applied.RouteB.attach Applied.RouteB.decodePM
    Applied.OverlapReuse.metrics Applied.RouteB.projection
    Applied.Route.comparison Applied.Route.prefixLaw
    Applied.Route.peerLaw Applied.Route.replies
    Applied.Route.searches Applied.Route.positions
    Applied.Route.run Applied.Route.prover
    Security.Predicates.Polynomial.read Theory.Oracle.Original.nonce
    Theory.Oracle.Partners.partners Theory.Oracle.Partners.effort Applied.SignedEntries.paid""")
forbidden = names("""Security.Concrete.PublicSlots.complete Security.Concrete.PublicSlots.predicates
    Security.Concrete.NativeRead.qualified Security.Concrete.DisjointFamily.qualified
    Security.Concrete.PublicScore.resolve Applied.SignedSeparate.ps Applied.SignedSeparate.bbs
    Applied.SignedDate.keyed Applied.IssuedRecovery.suite Applied.IssuedRecovery.range
    Applied.AfterShows.afterShows Theory.Oracle.Multiuser.multiuser""")
needed = names("Applied.Route.project Applied.OverlapReuse.fromDate Applied.RouteB.policy")
require(names("Security.Predicates.Polynomial.read") <= values["CredProofs.Applied.RouteB.decodePM"],
        "PM theorem body")
require(not paid & closure("CredProofs.Applied.OverlapReuse.fromDate", deps), "standalone bound")

for scheme in ("ps", "bbs"):
    r = "CredProofs.Applied.OverlapReuse." + scheme
    family = closure(r, deps)
    require(names("Applied.RouteB.loggedTransfer") <= family and
            not names("Applied.RouteB.openingTransfer") & family, "numerical opening bound provenance")
    require("CredProofs.Applied.SignedDate." + scheme in values[r], "direct theorem call")
    require("CredProofs.Applied.Route.project" in values[r], "projected prover")
    require("CredProofs.Applied.OverlapReuse.reuse" in family, "same wrapper")
# Unlike the concrete bound, the shared implication does not even take
# a certified DATE installation. Inspect it independently of the final roots.
for sub in ("loggedTransfer", "openingTransfer"):
    names_here = closure("CredProofs.Applied.RouteB." + sub, deps)
    require(not names_here & (paid | forbidden | names(
        "Security.Concrete.DateOnly.qualified Security.Predicates.Digits.read "
        "Applied.SignedDate.ps Applied.SignedDate.bbs Applied.SignedEntries.paid")), sub)
    require(names("Security.Predicates.Polynomial.read Applied.Route.comparison "
                  "Applied.RouteB.inclusion Applied.RouteB.attach") <= names_here, sub)
    print("PASS", sub, len(names_here), "declarations")

lines = ["root\tposition\tdeclarations\tmodules\twithout_signed_date\tonly_via_signed_date\ttyped_graph_sha256"]
for alg, other in [("ps", "bbs"), ("bbs", "ps")]:
    root = "CredProofs.Applied.OverlapReuse." + alg
    old = "CredProofs.Applied.SignedDate." + alg
    complete, rest = check_controls(root, old, deps, values,
        forbidden | {"CredProofs.Applied.SignedDate." + other}, needed)
    require(not any(n.startswith(("CredProofs.Model.Service.", "CredProofs.Applied.RegisteredRows.",
                                  "CredProofs.Applied.HolderRelease.")) for n in complete), "controller")
    msg = "".join(f"{n}\t{decl[n][1]}\t{' '.join(decl[n][-1])}\n" for n in sorted(complete))
    pos = str(module_path(decl[root][0])) + ":" + str(decl[root][2])
    lines.append("\t".join(map(str, (root, pos, len(complete), len({decl[n][0] for n in complete}),
                  len(rest), len(complete-rest), sha256(msg.encode()).hexdigest()))))
    print("PASS", root, "direct", old, "closure", len(complete), "after cut", len(rest))

tables = {"RouteDependencies": lines,
          "RouteDeclarations": ["name\tmodule\tkind\tfirst\tlast\ttyped_edges_sha256"] +
              ["\t".join(map(str, (n, *decl[n][:4], sha256(" ".join(decl[n][4]).encode()).hexdigest())))
               for n in sorted(own)]}
for label, records in tables.items():
    text = "\n".join(records) + "\n"
    require(Path("Evidence", label + ".tsv").read_text() == text, label)
print("PASS 10 controls, 202 declaration records, loaded modules / declarations / emissions", *totals)
