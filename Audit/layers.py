"""Layer, syntax and dependency checks scoped from the CR-10 source audit."""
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
    'Security':'d', 'Applied':'e', 'Results':'e', 'Impl':'i', 'Vectors':'v'}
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
project = {'.'.join(p.with_suffix('').parts):p for p in Path("CredProofs").rglob("*.lean")}

sourceFiles = {m: f for m,f in project.items() if layer(m) in ("0","1","2","3","g","c","root")}
addRoot = "CredProofs.Paper.Generic.Addition"
addSurface = {addRoot, *("CredProofs.Model.Addition" + x for x in ("","Recovery","Wallet","Example"))}
requestRoot = "CredProofs.Paper.Generic.RequestScope"
loggedRoot = "CredProofs.Paper.Generic.LoggedRecovery"
loggedSurface = {loggedRoot, "CredProofs.Model.Logged", "CredProofs.Model.LoggedExample"}
requestSurface = {requestRoot}
files = set(sourceFiles) - addSurface - loggedSurface - requestSurface
imports = {}
appendix_counts = dict.fromkeys('BCDE',0)
for m,p in sourceFiles.items():
    text = p.read_text()
    l = layer(m)
    check(l in ['0','1','2','3','g','c','root'],p,"stage")
    check(len(text.splitlines()) <= 300,p,"split file")
    src = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    bad = re.search(r"\b(sorry|admit|axiom|unsafe|partial|extern|implemented_by|native_decide|bv_decide|skipKernelTC|set_option|opaque|private|theorem|lemma|example|macro|elab|syntax|run_meta|run_cmd|initialize)\b|decide\s*\+\s*native|local\s+notation",src)
    check(not bad,p,bad.group() if bad else "")
    decls = re.findall(r"(?m)^(?:noncomputable )?(?:def|structure|abbrev|inductive)\s",src)
    docs = re.findall(r"/--((?:(?!-/).)*?)-/\s*(?:noncomputable )?(?:def|structure|abbrev|inductive)\s",text,re.S)
    check(len(decls)==len(docs),p,'docstrings',len(decls),len(docs))
    for doc in docs:
        if '§' in doc:
            continue
        anchor = re.match(r"\s*App\. ([B-E])(?:\.[A-E])?(?:–[A-E])?,", doc)
        check(anchor,p,'missing section or mapped appendix anchor',doc)
        source = dict(B="composition",C="cores",D="recovery",E="privacy")[anchor[1]]
        check(f"annexes/{source}.tex" in text,p,'missing source for appendix anchor',doc)
        appendix_counts[anchor[1]]+=1
    names = re.findall(r"(?m)^import ([A-Za-z0-9_.]+) *$",src)
    check(len(names)==len(re.findall(r"\bimport\b",src)) and names,p,"import syntax")
    imports[m]=[]
    for name in names:
        if name.split(".")[0] in {"Lean","Mathlib","VCVio"}:
            check(l=="0",p,"external import",name)
        else:
            check(name in sourceFiles and permit(l,layer(name)),p,"invalid import",name)
            imports[m].append(name)
memo={}
def closure(m,trail=()):
    check(m not in trail,"cycle",m)
    if m not in memo:
        memo[m]={m}.union(*(closure(n,trail+(m,)) for n in imports[m]))
    return memo[m]
used=closure("CredProofs.Statements")
check(used==set(files),"unreachable",sorted(set(files)-used))
check(closure(addRoot)-used==addSurface, "exact supplementary statement closure")
check(closure(requestRoot) - used == {requestRoot, 'CredProofs.Model.Addition'},
      'request propositions may only add the approved addition model')
check(closure(loggedRoot) - used == loggedSurface | {
    'CredProofs.Model.Addition', 'CredProofs.Model.AdditionRecovery', 'CredProofs.Model.AdditionWallet'},
    'logged propositions only add the approved wallet interfaces')
check(all(layer(n) not in {"3","c"} for m in sourceFiles if layer(m)=="g" for n in closure(m)), "generic closure")
for mod,p in project.items():
    if mod in sourceFiles: continue
    l=layer(mod)
    check(l in ['a','b','d','e'], mod,'proof stage')
    code=p.read_text()
    check(len(code.splitlines())<=300,p,'split proof')
    code=re.sub(r'/\-.*?\-/|--[^\n]*', '',code,flags=re.S)
    bad=re.search(r'\b(sorry|admit|axiom|unsafe|partial|extern|implemented_by|native_decide|bv_decide|skipKernelTC|set_option|opaque|example|macro|elab|syntax|run_meta|run_cmd|initialize)\b|decide\s*\+\s*native',code)
    check(not bad,p,bad.group() if bad else '')
    deps=re.findall(r'(?m)^import ([A-Za-z0-9_.]+) *$',code)
    check(len(deps)==len(re.findall(r'\bimport\b',code)) and deps,p,'proof import syntax')
    imports[mod]=[]
    approved = {
        'CredProofs.Lemmas.Primality': [
          'Mathlib.Algebra.Field.ZMod','Mathlib.Tactic.Primality.Lucas',
          'Mathlib.Tactic.NormNum.Prime','VCVio.OracleComp.Constructions.SampleableType.Measure'],
        'CredProofs.Lemmas.Algebra': ['Mathlib.Data.Nat.Size','Mathlib.Tactic.Module'],
        'CredProofs.Lemmas.Probability.Variation':
          ['VCVio.OracleComp.EvalDist.Sum', 'VCVio.EvalDist.MeasureTVDist.Bind'],
        'CredProofs.Lemmas.Probability.Sampling':
          ['VCVio.OracleComp.Constructions.WithoutReplacement.Exchangeable']}
    external = mod in approved
    for dep in deps:
        if dep.split('.')[0] in {'Lean','Mathlib','VCVio'}:
            check(external and l=='a',p,'external proof import',dep)
        else:
            check(dep in project and permit(l,layer(dep)),p,'invalid proof import',dep)
            imports[mod].append(dep)
    if external:
        check(deps==approved[mod],
              p,'P1 dependency boundary')
        check(not re.sub(r'(?m)^import .+$','',code).strip(),p,'import-only module')

check(closure("CredProofs.Results.VII") <= closure("CredProofs.Results.Concrete"), "missing registered results")
for m in project:
    if layer(m) == "d":
        check(all(layer(n) not in {"g","b","c","e"} for n in closure(m)),m,"security boundary")
check(all(layer(n) not in {'3','c'} for n in closure('CredProofs.Results.V')), "generic result isolation")
check(all(layer(n) not in {'3','c','d'} for n in closure('CredProofs.Results.LoggedRecovery')), "generic log isolation")
check(appendix_counts == {"B": 47, "C": 61, "D": 66, "E": 18}, "appendix anchor inventory")
print("LAYERS PASS", len(project), "submodules including",len(files), "earlier statement modules and", len(sourceFiles)-len(files), "supplement statement modules")
if __name__ == "__main__":
    packages=json.loads(Path("lake-manifest.json").read_text())["packages"]
    check(len(packages)==13,"package count")
    check([(x['name'],x['rev'],x['url']) for x in packages] ==
          [(r['package'],r['revision'],r['upstream']) for r in rows('Dependencies')], "dependency index")
    for x in packages:
        d=Path(".lake/packages")/x["name"]
        check(subprocess.check_output(["git","-C",d,"rev-parse","HEAD"],text=True).strip()==x["rev"],x["name"])
        check(not subprocess.check_output(["git","-C",d,"status","--porcelain","--untracked-files=no"]),x["name"],"tracked changes")
    print("PACKAGES PASS", len(packages))
