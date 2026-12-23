"""Source and import checks for the paper-first statement checkpoint."""
import csv
import json
from pathlib import Path
import re
import subprocess

def check(ok, *message):
    if not ok:
        raise SystemExit("FAIL " + " ".join(map(str, message)))

def rows(name):
    with open(f"Evidence/{name}.tsv", newline="") as src:
        result = list(csv.DictReader(src, delimiter="\t"))
    check(all(None not in row and None not in row.values() for row in result), name)
    return result

layers = {
    'Foundations':'0', 'Primitives':'1', 'Model':'2', 'Schemes':'3',
    'Paper.Generic':'g', 'Paper.Concrete':'c', 'Lemmas':'a', 'Theory':'b',
    'Security':'d', 'Results':'e', 'Impl':'i', 'Vectors':'v'}
edges = dict(zip("0123gcabdeiv", [
    "0", "01", "012", "0123", "012g", "0123gc", "0a", "012gab",
    "0123ad", "0123gcabde", "0123ai", "iv"]))
def layer(m):
    if m == 'CredProofs.Statements':
        return 'root'
    for k,v in layers.items():
        if m.startswith(f"CredProofs.{k}."):
            return v
    raise ValueError(f"Unknown module {m}")

def permit(a,b):
    if a == 'root':
        return b in '0123gc' and len(b) == 1
    return b in edges[a] and len(b) == 1

for a,b in [('b','3'),('b','c'),('d','g'),('d','b'),('g','3'),('c','a'),('3','g')]:
    check(not permit(a,b), 'forbidden test', a,b)
check(permit('g','2') and permit('d','a') and permit('c','g'), "valid edges")
files = {'.'.join(p.with_suffix('').parts):p for p in Path("CredProofs").rglob("*.lean")}
check(Path("CredProofs.lean").read_text().splitlines()[0] == "import CredProofs.Statements", "root")
imports = {}
for m,p in files.items():
    text = p.read_text()
    l = layer(m)
    check(l in ['0','1','2','3','g','c','root'],p,"stage")
    check(len(text.splitlines()) <= 300,p,"split file")
    src = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    bad = re.search(r"\b(sorry|admit|axiom|unsafe|partial|extern|implemented_by|native_decide|bv_decide|skipKernelTC|set_option|opaque|private|theorem|lemma|example|macro|elab|syntax|run_meta|run_cmd|initialize)\b|decide\s*\+\s*native|local\s+notation",src)
    check(not bad,p,bad.group() if bad else "")
    decls = re.findall(r"(?m)^(?:noncomputable )?(?:def|structure|abbrev|inductive)\s",src)
    docs = re.findall(r"/--(?:(?!-/).)*?§(?:(?!-/).)*?-/\s*(?:noncomputable )?(?:def|structure|abbrev|inductive)\s",text,re.S)
    check(len(decls)==len(docs),p,'docstrings',len(decls),len(docs))
    names = re.findall(r"(?m)^import ([A-Za-z0-9_.]+) *$",src)
    check(len(names)==len(re.findall(r"\bimport\b",src)) and names,p,"import syntax")
    imports[m]=[]
    for name in names:
        if name.split(".")[0] in {"Lean","Mathlib","VCVio"}:
            check(l=="0",p,"external import",name)
        else:
            check(name in files and permit(l,layer(name)),p,"invalid import",name)
            imports[m].append(name)
def closure(m,trail=()):
    check(m not in trail,"cycle",m)
    return {m}.union(*(closure(n,trail+(m,)) for n in imports[m]))
used=closure("CredProofs.Statements")
check(used==set(files),"unreachable",sorted(set(files)-used))
check(all(layer(n) not in {"3","c"} for m in files if layer(m)=="g" for n in closure(m)), "generic closure")
packages=json.loads(Path("lake-manifest.json").read_text())["packages"]
check(len(packages)==13,"package count")
for x in packages:
    d=Path(".lake/packages")/x["name"]
    check(subprocess.check_output(["git","-C",d,"rev-parse","HEAD"],text=True).strip()==x["rev"],x["name"])
    check(not subprocess.check_output(["git","-C",d,"status","--porcelain","--untracked-files=no"]),x["name"],"tracked changes")
for reg,n in [('Labels',100),('Claims',76),('Matrix',20),('Bounds',4),('Provenance',0),('SurfaceLemmas',0)]:
    check(len(rows(reg))==n,reg,n)
check(rows("PaperGaps")[1]['status']=="paper-only","G02")
print(f"SOURCE PASS {len(used)} modules, {len(packages)} package pins, no first-party ports")

labels=rows("Labels")
index=rows("Statements")
targets=rows("Targets")
gaps=rows("ProfileGaps")
matrix=rows("Matrix")
names={r['name'] for r in index}
check(len(index)==len(names)>16,"missing or duplicate propositions")
check(len(set(r['label'] for r in labels))==100,"duplicate label")
check(not any(r['lean_proof'] for r in labels),"premature proof name")
check({r['label']:r['name'] for r in index if r['kind']=='named'}==
      {r['label']:r['lean_statement'] for r in labels if r['role']=='named claim' and r['status']=='in scope'},"named proposition map")
check(sum(r['kind']=="named" for r in index)==16,"expected 16 unblocked names")
check({t["id"] for t in targets if t['status']=='pending-G02'}=={t['id'] for t in gaps}
      =={f"S{i:02}" for i in range(1,24)}, "profile gaps")
check({r['id'] for r in targets}=={r['id'] for r in rows("Claims")} and len(targets)==76,"target inventory")
for r in index:
    path=files[r['module']]
    check(r['status']=='unreviewed',r["name"],"unexpected freeze")
    check(re.search(r'^def .* : Prop :=',path.read_text().splitlines()[int(r['line'])-1]),r["name"],"source line")
expected={(m,i) for m,p in files.items() if m.startswith("CredProofs.Paper.")
    for i,line in enumerate(p.read_text().splitlines(),1) if re.search(r'^def .* : Prop :=',line)}
check(expected=={(r["module"],int(r["line"])) for r in index},"unindexed draft")
ops="compose addPredicate replaceCore replacePredicate removePredicate".split()
props="completeness knowledge issuance privacy".split()
check({(r['operation'],r['property']) for r in matrix}=={(o,p) for o in ops for p in props},"incomplete matrix")
check(all(r['decision']=='draft' and r['conjuncts'] for r in matrix),"matrix status")
print("INDEX PASS 100 source labels, 76 obligations and boundaries, 23 concrete holds")

with open("Audit/Sanity/Cases.tsv") as src:
    plans=list(csv.DictReader(src,delimiter="\t"))
check(len(plans)==len(index) and
      {"CredProofs.Paper."+r['name'] for r in plans}==names and
      all(r["positive_case"] and r["premise_or_boundary_to_test"] for r in plans),
      "missing or duplicate planned sanity tests")
check(all(r['status']=="pending-G02" for r in gaps),"concrete boundary")
print("SANITY PLAN",len(plans),"entries, no Lean proofs run")

paper_labels={r["label"] for r in labels}
source_map={r["tex_file"]:r for r in rows("Sources")}
check(len(paper_labels)==100 and sum(int(v["labels"]) for v in source_map.values())==100,"paper counts")
for row in labels:
    src=source_map[row["tex_file"]]
    check(0<int(row["line"])<=int(src["lines"]),"source location",row["label"])
    if row["status"]=="gap":
        check(not row["lean_statement"],"misleading pending destination",row["label"])
check({r['label'] for r in rows("Environments")}==
      {r['label'] for r in index if r['kind']=='named'}|{"prop:after-shows"},"named inventory")
check({r['claim'] for r in rows("Bounds")}=={'S16','S17','S20','S21'},"attribution row inventory")
check({r['key'] for r in rows("Obligations")}=={f"U{i:02}" for i in range(1,18)},"role inventory")
check(len(rows("Vectors"))==0,"R7 vectors are deferred")
for m in files:
    if m.startswith("CredProofs.Paper."):
        text=files[m].read_text()
        for r in index:
            if r["module"]==m:
                line=text.splitlines()[int(r["line"])-1].replace('«','').replace('»','')
                check(r['name'].endswith('.'+line.split()[1]),'declaration location',r['name'])
print("PAPER PASS 17 named sources, 16 drafts, 1 held, 4 attribution rows pending")
