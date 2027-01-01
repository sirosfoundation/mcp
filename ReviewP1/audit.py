"""Read the corresponding Lean kernel environment dump and check the study's proof paths."""
import hashlib
import pathlib
import sys

K = "P1"
root = pathlib.Path("Review" + K)
base = pathlib.Path("Evidence/Integrity.tsv")

def digest(b):
    return hashlib.sha256(b).hexdigest()

def need(value, message):
    if not value:
        raise ValueError(message)

need(digest(base.read_bytes()) == "d5afa8e2fffb6fee004b6951f5781d47bd25539f8c6e187a58d0712c645885dc",
     "wrong parent inventory")
for line in base.read_text().splitlines()[1:]:
    name, mode, h = line.split("\t")
    p = pathlib.Path(name)
    need(p.is_file() and not p.is_symlink() and digest(p.read_bytes()) == h.replace(":", "")
         and bool(p.stat().st_mode & 0o111) == bool(int(mode)), "parent " + name)
print("Parent source and mode check passed")

decl, types, raw, modules, totals = {}, {}, {}, set(), ()
for row in pathlib.Path(sys.argv[1]).read_text().splitlines():
    a = row.split("\t")
    if a[0] == "DECL":
        _, mod, kind, n, first, last, *edges = a
        need(n not in decl, n)
        decl[n] = (mod, kind, first, last, sorted(edges))
    elif a[0] == "MODULE":
        modules.add(a[1])
    elif a[0] == "TYPE":
        need(len(a) == 4 and a[1] not in types, a[1])
        types[a[1]] = (",".join(sorted(filter(None, a[2].split(",")))), a[3])
    elif a[0] == "RAW":
        need(len(a) == 3 and a[1] not in raw, a[1])
        raw[a[1]] = digest(a[2].encode())
    elif a[0] == "TOTAL":
        totals = tuple(map(int, a[1:]))
    elif row:
        raise ValueError(row[:130])
need(totals == (169, 3656, 3672) and totals[:2] == (len(modules), len(decl)), "import coverage")
own = {n for n, d in decl.items() if d[0].startswith(K+".")}
need(types.keys() == raw.keys() and types.keys() <= own and len(types) == 99, "surface")
sources = {str(p.with_suffix("")).replace("/", ".") for p in pathlib.Path(K).rglob("*.lean")}
need(sources == {m for m in modules if m.startswith(K+".")}, "missing module")
deps = {n: {e[1:] for e in d[-1]} for n, d in decl.items()}
vals = {n: {e[1:] for e in d[-1] if e.startswith("v")} for n, d in decl.items()}
need(all(xs <= decl.keys() for xs in deps.values()), "unknown edge")
print("Environment", totals, "study", len(sources), "modules", len(own), "declarations",
      sum(decl[n][1] == "thm" for n in own), "theorems including generated")

def walk(n, g):
    live, todo = {n}, [n]
    while todo:
        for x in g[todo.pop()]:
            if x not in live:
                todo.append(x)
                live.add(x)
    return live

def full(words):
    return {"CredProofs."+w for w in words.split()}

def graph_digest(ns):
    return digest("".join(f"{n}\t{decl[n][0]}\t{decl[n][1]}\t{' '.join(decl[n][-1])}\n"
                          for n in sorted(ns)).encode())

def position(n):
    m, _, lo, hi, _ = decl[n]
    return f"{m.replace('.', '/')}.lean:{lo}-{hi}"

results = ["root\tlocation\tclosure\tbody_closure\tmodules\tgraph_sha256"]
controls = []
paths = ["root\tdependency\trequirement\tlocation\tproof_body_path"]
exclusions = ["root\texcluded\tstatus"]
def path_to(n, t):
    from collections import deque
    queue = deque([(n,)])
    visited = {n}
    while queue:
        chain = queue.popleft()
        if chain[-1] == t:
            return " -> ".join(chain)
        for child in sorted(vals[chain[-1]] - visited):
            visited.add(child)
            queue.append(chain + (child,))
    raise ValueError(t)


def record(n):
    c = walk(n, deps)
    results.append("\t".join(map(str, (n, position(n), len(c), len(walk(n, vals)),
                         len({decl[j][0] for j in c}), graph_digest(c)))))

def negative(n, label, check):
    try:
        check()
    except ValueError as err:
        need(str(err) == label, f"unexpected failure {err}")
        controls.append((n, label))
    else:
        raise ValueError("missed control "+label)

def check_root(short, must="", exclude="", immediate="", block=()):
    n = "CredProofs."+short
    pos, neg, direct = full(must), full(exclude), full(immediate)
    need(n in types, "no exported type "+n)
    def validate(g, v):
        all_refs = walk(n, g)
        need(direct <= v[n], "direct proof call")
        need(pos <= walk(n, v), "missing proof path")
        need(not neg & all_refs and not any(decl[d][0].startswith(block)
                                              for d in all_refs), "forbidden path")
    if not pos <= walk(n, vals):
        raise ValueError((n, sorted(pos - walk(n, vals))))
    validate(deps, vals)
    record(n)
    for t in sorted(pos | direct):
        paths.append("\t".join((n,t,"direct" if t in direct else "body path",position(t),path_to(n,t))))
    for t in sorted(neg):
        exclusions.append("\t".join((n,t,"outside closure" if t in deps else "not loaded")))
    for mod in sorted(block):
        exclusions.append("\t".join((n,mod+"*","outside closure")))
    if direct:
        negative(n, "direct proof call", lambda: validate(deps, {**vals, n: vals[n]-direct}))
    if pos and not direct:
        negative(n, "missing proof path", lambda: validate(deps, {**vals, n: set()}))
    if neg:
        candidates = sorted(neg & deps.keys())
        need(candidates, "no live control for " + n)
        negative(n, "forbidden path", lambda: validate({**deps, n: deps[n] | {candidates[0]}}, vals))
    return n

common = """ReplayExtension.transfer ReplayExtension.promote ReplayExtension.comparison
ReplayExtension.peerLaw ReplayExtension.countedLaw ReplayExtension.countedReplies
ReplayExtension.searches ReplayExtension.positions ReplayExtension.prover ReplayExtension.filled"""
paid = """Applied.EntryCost.bound Applied.EntryCost.publicCase Applied.Recovery.entries
Applied.SignedEntries.publicCase Theory.Oracle.Partners.replay"""
excluded = """Applied.Route.comparison Applied.RouteB.loggedTransfer Applied.RouteB.openingTransfer
Applied.OverlapReuse.ps Applied.OverlapReuse.bbs Applied.OverlapReuse.fromDate Applied.OverlapReuse.reuse
Security.Concrete.PublicSlots.complete Security.Concrete.PublicSlots.predicates
Security.Concrete.NativeRead.qualified Security.Concrete.DisjointFamily.qualified
Security.Concrete.PublicScore.resolve Applied.SignedSeparate.ps Applied.SignedSeparate.bbs
Applied.SignedDate.keyed Applied.IssuedRecovery.suite Applied.IssuedRecovery.range
Applied.AfterShows.afterShows Theory.Oracle.Multiuser.multiuser"""
for kind in ("loggedTransfer", "openingTransfer", "atBudget", "priced"):
    check_root("ReplayExtension."+kind, common, excluded + " "+paid,
               block=("CredProofs.Applied.", "CredProofs.Schemes.",
                      "CredProofs.Security.Concrete.", "P1.Applications", "P1.Example"))
for kind in ("logged", "opening"):
    check_root("ReplayApplications."+kind,common+" ReplayExtension."+kind+"""Transfer
       Applied.RouteB.attach Applied.RouteB.decodePM Security.Predicates.Polynomial.read""",
       excluded + " "+paid)
check_root("ReplayExtension.Example.c3","""ReplayExtension.Example.half
    ReplayExtension.Example.oldZero ReplayExtension.Example.first ReplayExtension.Example.early
    ReplayExtension.Example.another ReplayExtension.Example.facts""","ReplayExtension.transfer",
    block=("CredProofs.Applied.", "P1.Applications", "CredProofs.Security.Concrete."))
check_root("ReplayExtension.Example.unequal","ReplayExtension.Example.first ReplayExtension.Example.early")
check_root("ReplayExtension.Example.finite","ReplayExtension.Example.uniform ReplayExtension.Example.order")
check_root("ReplayExtension.Example.projection","ReplayExtension.Example.prior")
check_root("ReplayExtension.Example.changed")
check_root("ReplayApplications.sharp")
for alg, other in [("ps","bbs"), ("bbs","ps")]:
    old = "Applied.SignedDate."+alg
    n = check_root("ReplayApplications."+alg, common+" "+paid+""" ReplayApplications.issued
      ReplayApplications.viaGeneric ReplayApplications.logged ReplayApplications.measures
      ReplayExtension.loggedTransfer ReplayExtension.resources
      Applied.RouteB.attach Applied.RouteB.decodePM Security.Predicates.Polynomial.read
      Theory.Oracle.Original.nonce Theory.Oracle.Partners.partners Theory.Oracle.Partners.effort""",
      excluded+" Applied.SignedDate."+other+" ReplayExtension.openingTransfer",
      old+" Applied.Route.project ReplayApplications.issued Applied.RouteB.policy")
    def cut(edges):
        rest = walk(n, {**edges, n:edges[n]-full(old)})
        need(not rest & full(paid), "second issuer reduction")
        need(full(common) <= rest, "lost generic increment")
        return rest
    rest = cut(deps)
    negative(n, "second issuer reduction",
             lambda: cut({**deps, n:deps[n] | full("Applied.EntryCost.bound")}))
    negative(n, "lost generic increment",
             lambda: cut({**deps, n:deps[n] - full("ReplayApplications.issued")}))
    print(alg, "closure", len(walk(n, deps)), "remaining after signed DATE cut",len(rest))

check_root("BirthWindow.strict")
check_root("BirthWindow.inRange","Security.Predicates.Interval.verify")
check_root("BirthWindow.window")
for alg, other in [("ps","bbs"), ("bbs","ps")]:
    old = "Applied.SignedDate."+alg
    n = check_root("BirthWindow."+alg, common+" "+paid+""" BirthWindow.issued
      BirthWindow.applyEarlier BirthWindow.tags BirthWindow.retains BirthWindow.attaches
      BirthWindow.reconcile BirthWindow.window ReplayExtension.priced ReplayExtension.resources
      Security.Predicates.Digits.read Theory.Oracle.Partners.effort""",
      excluded+" Applied.SignedDate."+other+""" Applied.RouteB.policy Applied.RouteB.attach
      Security.Predicates.Polynomial.read ReplayApplications.issued""",
      old+" Applied.Route.project BirthWindow.issued")
    def remove_old(edges):
        rest = walk(n, {**edges, n:edges[n]-full(old)})
        need(not rest & full(paid), "second issuer reduction")
        need(full(common) <= rest, "lost generic increment")
        return rest
    rest = remove_old(deps)
    negative(n, "second issuer reduction",
             lambda: remove_old({**deps, n:deps[n] | full("Applied.EntryCost.bound")}))
    negative(n, "lost generic increment",
             lambda: remove_old({**deps, n:deps[n] - full("BirthWindow.issued")}))
    print("two dates", alg, "closure", len(walk(n, deps)), "remaining after signed DATE cut",len(rest))

out = pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
def write(name, lines):
    (out / name).write_text("\n".join(lines)+"\n")

write("Roots.tsv", results)
write("Paths.tsv", paths)
write("Exclusions.tsv", exclusions)
write("Controls.tsv", ["root\trejected_mutation"] + ["\t".join(c) for c in controls])
write("Statements.tsv", ["name\tlocation\taxioms\ttype_repr_sha256\tlean_type"] +
    ["\t".join((n, position(n), types[n][0], raw[n], types[n][1])) for n in sorted(types)])
write("Dependencies.tsv", ["name\tmodule\tkind\tfirst\tlast\tedges_with_type_t_or_body_v"] +
    ["\t".join((n, *decl[n][:-1], " ".join(decl[n][-1]) or "-")) for n in sorted(own)])
write("Environment.tsv", ["module\tdeclarations\tgraph_sha256"] + [
    "\t".join((m,str(len(ns)),graph_digest(ns))) for m in sorted(modules)
    for ns in [{n for n in decl if decl[n][0] == m}]])
print("Checked", len(results)-1, "roots and", len(controls), "negative controls")
print("All imported first-party axioms checked against propext, Classical.choice and Quot.sound")
print("Full graph SHA256",graph_digest(decl))
