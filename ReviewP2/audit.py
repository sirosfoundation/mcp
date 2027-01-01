"""Read the corresponding Lean kernel environment dump and check the study's proof paths."""
import hashlib
import pathlib
import sys

K = "P2"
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
need(totals == (65, 1614, 1627) and totals[:2] == (len(modules), len(decl)), "import coverage")
own = {n for n, d in decl.items() if d[0].startswith(K+".")}
need(types.keys() == raw.keys() and types.keys() <= own and len(types) == 95, "surface")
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
