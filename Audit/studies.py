"""Read the corresponding Lean kernel environment dump and check the study's proof paths."""
import hashlib
import pathlib
import sys

import csv
from collections import Counter

source = pathlib.Path(sys.argv[1])
root = pathlib.Path("Evidence/Studies")
def digest(b):
    return hashlib.sha256(b).digest().hex(":")

def need(value, message):
    if not value:
        raise ValueError(message)

profile = list(csv.DictReader(open("Evidence/StudySources.tsv"), delimiter="\t"))
mapped = {r["to_module"]:r["from_module"] for r in profile}
own_modules = set(mapped) | {"CredProofs.Applied.Extension.Opening"}
need(len(own_modules) == 32, "study modules")
pinned = {r["name"]:r for r in csv.DictReader(open(root/"TypeComparison.tsv"), delimiter="\t")}
need(len(pinned) == 194 and Counter(x["source"] for x in pinned.values()) == {"P1":99,"P2":95},
     "expected input signatures")
need(digest((root/"TypeComparison.tsv").read_bytes()) ==
     "fd:de:98:96:9b:7e:a3:37:b6:74:5f:78:d1:91:77:f1:8f:b1:7c:69:35:4c:f2:6d:f9:b3:88:45:4b:59:d8:0d",
     "prior type fingerprints")


historical = {}
prior_controls = []
pins = {
    "P1Dependencies": "22:fa:9d:ff:dc:b6:54:82:44:14:fd:fb:66:db:f2:0a:e8:ba:5e:96:90:d2:d4:ed:ca:6b:6d:9d:1a:1b:3a:a1",
    "P1Controls": "b7:0f:24:c2:00:ac:e6:23:b8:27:95:ec:e5:06:07:69:2c:07:d8:5c:89:d4:41:9c:48:df:5d:5c:46:3f:f1:32",
    "P2Dependencies": "3d:44:cd:3e:3c:e1:28:f2:26:76:a5:7c:77:a5:1e:1a:a4:54:05:be:5e:f7:8c:b0:e4:93:6f:fa:37:12:9a:cc",
    "P2Controls": "2c:0f:e7:5e:77:a4:dc:45:3c:dd:53:e5:84:b5:54:92:b4:27:4a:7e:3c:02:7b:e6:68:a0:8f:c0:d1:7e:01:a5",
}

def relocate(name):
    for new, old in mapped.items():
        name = name.replace(old + ".", new + ".")
        name = name.replace(old.replace(".", "_") + "_", new.replace(".", "_") + "_")
    return name.replace("DateDomain.Provider.Classes.admit", "DateDomain.Provider.Classes.admitted")

for table, expected in pins.items():
    f = root/"Inputs"/(table+".tsv")
    need(digest(f.read_bytes()) == expected, "study source inventory " + table)
    for line in f.read_text().splitlines()[1:]:
        if table.endswith("Controls"):
            prior_controls.append(tuple(line.split("\t")))
        else:
            orig, owner, kind, lo, hi, edges = line.split("\t")
            name = relocate(orig)
            need(name not in historical, orig)
            refs = [] if edges == "-" else sorted(map(relocate, edges.split()))
            historical[name] = (owner,kind,lo,hi,refs)

def compare(n, current):
    row = pinned[n]
    need(row["source"] == historical[n][0][:2], n)
    need(digest(current.encode()) == row["after_sha256"], n)
    # Reverse only name changes in the reported type representation.
    earlier = current.replace("`admitted ", "`admit ")
    reason = ["identifier"] if current != earlier else []
    for m, old in mapped.items():
        earlier = earlier.replace("«_@»." + m + " ", "«_@»." + old + " ")
    if "«_@».P1." in earlier or "«_@».P2." in earlier:
        reason.append("module hygiene")
    need(row["difference"] == (" + ".join(reason) or "identical"), "change classification " + n)
    need(digest(earlier.encode()) == row["before_sha256"], "earlier type " + n)

decl, types, raw, modules, totals = {}, {}, {}, set(), ()
for row in (source/"Scan.tsv").read_text().splitlines() + (source/"Studies.tsv").read_text().splitlines():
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
        if a[1] in pinned:
            compare(a[1], a[2])
    elif a[0] == "SIGNATURES":
        need(a[1:] == ["198"], "total signatures")
    elif a[0] == "TOTAL":
        totals = tuple(map(int, a[1:]))
    elif row:
        raise ValueError(row[:130])
need(totals == (454, 8007, 8096) and totals[:2] == (len(modules), len(decl)), "import coverage")
own = {n for n, d in decl.items() if d[0] in own_modules}
new = {"CredProofs.BirthWindow."+x for x in ("included","forgetMembership","psOpening","bbsOpening")}
need(types.keys() == raw.keys() == pinned.keys() | new, "surface")
shared = set(historical) - own
need(len(historical) == 609 and len(shared) == 6, "study declaration overlap")
for n,(module, kind, lo, hi, edges) in historical.items():
    need(decl[n][1:] == (kind, lo, hi, edges), "original graph drift " + n)
    if n in shared:
        need(kind == "thm" and lo == hi == "0" and ".eq_" in n, "unexpected shared name " + n)
    else:
        need(mapped[decl[n][0]] == module, "study owner " + n)
need(own - set(historical) == {n for n,s in decl.items() if s[0] == "CredProofs.Applied.Extension.Opening"},
     "unaccounted new declaration")
need(types.keys() <= own | shared, "statement owners")
print("REGRESSION PASS 609 study declarations, 6 common generated equations, 194 normalized types")
sources = own_modules & modules
need(sources == own_modules and len(own) == 622, "missing module or declaration")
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
                      "CredProofs.Security.Concrete.", "CredProofs.Applied.Extension.Applications", "CredProofs.Theory.Oracle.Extension.Example"))
for kind in ("logged", "opening"):
    check_root("ReplayApplications."+kind,common+" ReplayExtension."+kind+"""Transfer
       Applied.RouteB.attach Applied.RouteB.decodePM Security.Predicates.Polynomial.read""",
       excluded + " "+paid)
check_root("ReplayExtension.Example.c3","""ReplayExtension.Example.half
    ReplayExtension.Example.oldZero ReplayExtension.Example.first ReplayExtension.Example.early
    ReplayExtension.Example.another ReplayExtension.Example.facts""","ReplayExtension.transfer",
    block=("CredProofs.Applied.", "CredProofs.Applied.Extension.Applications", "CredProofs.Security.Concrete."))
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

d = "DateDomain."
x = d+"Provider."
p = d+"Plan."
s9 = "Theory.Append.Knowledge.appendOpenedKnowledge"
s11 = "Theory.Append.Logged.appendIssuedRecovery"
routeA = """Theory.Composition.Knowledge.opening_error_le_core_add_family_add_bind
    Theory.Composition.Knowledge.joint_miss_le_core_miss_add_family_miss_add_conflict
    Theory.Composition.Issuance.issue_at"""
earlier = """DateDomain.Provider.guardedAt DateDomain.Provider.recoverBound
    DateDomain.Provider.marginals DateDomain.Provider.bindingLaw DateDomain.Provider.agree
    DateDomain.Window.extracted Security.Predicates.Digits.read DateDomain.sound"""
independent = """DateDomain.Plan.deadline DateDomain.Plan.deadlineBound
    DateDomain.Plan.deadlineRead Security.Predicates.Digits.read"""
standalone = """DateDomain.Provider.enlargedBound DateDomain.Provider.retainedBound
    DateDomain.lower DateDomain.Provider.always DateDomain.Provider.priorAlways
    DateDomain.Plan.take_ok DateDomain.wrapped Security.Predicates.Interval.verify"""
noissue = """DateDomain.Provider.Policy DateDomain.Provider.issuance DateDomain.Provider.loggedBound
    Model.Early.miss Model.Early.earlyRun Theory.Append.Logged.appendIssuedRecovery"""
noauth = """DateDomain.Provider.Domain DateDomain.Provider.byAuth DateDomain.Provider.knowledge"""
check_root(d+"square",d+"rectangle "+d+"pointwise")
check_root(x+"testsOrder",d+"square "+d+"Window.inRange "+d+"Window.accepts")
check_root(x+"notPairFailure",x+"respondsAtWrap "+d+"Window.honest_pair",x+"knowledge")
check_root(x+"restricts",p+"form")
check_root(x+"inTime",d+"Window.comparison "+d+"Window.accepts")
check_root(x+"later",d+"Window.comparison "+d+"Window.inRange")
check_root(x+"mismatchOrFailure",d+"sound "+d+"wrapped")
check_root(p+"deadline",independent,routeA+" "+s9+" "+s11)
check_root(x+"recoverBound","DateDomain.Provider.agree DateDomain.Window.extracted Security.Predicates.Digits.read",
           routeA+" "+noauth+" "+noissue)
check_root(x+"knowledge",earlier+" "+x+"byAuth",routeA+" "+noissue)
check_root(x+"excluded",standalone,routeA+" "+noauth+" "+noissue+" "+s9)
check_root(x+"contrast",earlier+" "+independent+" "+standalone+" "+s9+" "+x+"sameProjection",
           routeA+" "+noissue, x+"survives "+x+"excluded")
check_root(x+"loggedAddition",earlier+" "+independent+" "+s11+"""
    DateDomain.Provider.loggedBound DateDomain.Provider.loggedDomain
    DateDomain.Provider.throughSigning DateDomain.Provider.stepOK
    Theory.Composition.Issuance.forward_preserves_log_and_output_law
    Theory.Append.Wallet.projectWalletLaw""",
    routeA+" "+noauth+" "+s9+" Theory.Composition.Issuance.miss_le_opening_error_add_forgery",
    x+"issuance "+s11)
check_root(x+"viaSupport","""DateDomain.Provider.supportBound DateDomain.Provider.loggedDomain
    Theory.Composition.Issuance.explains_iff_exists_recovered""",
    noauth+" "+x+"loggedBound "+s11+" Model.Early.forge")
check_root(d+"oneCoordinate",d+"sound")
check_root(x+"box")
check_root(x+"signedBox")


need(len(results) == 37 and controls == prior_controls and len(controls) == 57, "prior audit coverage")
for alg in ("ps","bbs"):
    check_root("BirthWindow."+alg+"Opening", "BirthWindow.included Applied.SignedDate."+alg,
               "ReplayExtension.openingTransfer Applied.RouteB.openingTransfer Security.Predicates.Polynomial.read",
               "BirthWindow."+alg+" BirthWindow.forgetMembership")
need(len(results) == 39 and len(controls) == 61, "integrated controls")
need(not walk("CredProofs.ReplayExtension.openingTransfer", deps) &
     full("ReplayExtension.loggedTransfer Applied.SignedDate.ps Applied.SignedDate.bbs"),
     "generic opening transfer depends on logged transfer")
need(not walk("CredProofs.DateDomain.Provider.knowledge", deps) &
     full("DateDomain.Provider.loggedAddition DateDomain.Provider.loggedBound Model.Early.forge"),
     "unexpected issuance path")


out = source / "studies"
out.mkdir(parents=True, exist_ok=True)
def write(name, lines):
    data = ("\n".join(lines)+"\n").encode()
    (out / name).write_bytes(data)
    need(data == (root / name).read_bytes(), "study evidence drift " + name)

write("Roots.tsv", results)
write("Paths.tsv", paths)
write("Exclusions.tsv", exclusions)
write("Controls.tsv", ["root\trejected_mutation"] + ["\t".join(c) for c in controls])
write("Statements.tsv", ["name\tlocation\taxioms\ttype_repr_sha256\tlean_type"] +
    ["\t".join((n, position(n), types[n][0] or "-", raw[n], types[n][1])) for n in sorted(types)])
write("Dependencies.tsv", ["name\tmodule\tkind\tfirst\tlast\tedges_with_type_t_or_body_v"] +
    ["\t".join((n, *decl[n][:-1], " ".join(decl[n][-1]) or "-")) for n in sorted(own)])
write("Environment.tsv", ["module\tdeclarations\tgraph_sha256"] + [
    "\t".join((m,str(len(ns)),graph_digest(ns))) for m in sorted(modules)
    for ns in [{n for n in decl if decl[n][0] == m}]])
print("Checked", len(results)-1, "roots and", len(controls), "negative controls")
print("All imported first-party axioms checked against propext, Classical.choice and Quot.sound")
print("Full graph SHA256",graph_digest(decl))
