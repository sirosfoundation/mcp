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
for reg,n in [('Labels',97),('Claims',76),('Matrix',20),('Bounds',4),('Provenance',203),('SurfaceLemmas',0)]:
    check(len(rows(reg))==n,reg,n)
gapList=rows("PaperGaps")
check(len(gapList)==26 and {r["id"] for r in gapList}==
      {"G01","G02","G03"}|{f"S{i:02}" for i in range(1,24)}, "scope decisions")
check({r['id']:r['status'] for r in gapList if r['id'].startswith('G')}==
      dict(G01='RESOLVED',G02='INTERPRETED-BY-REFERENCE',G03='DEFER'),"G02 source decision")
check(rows('GapDecisions')==[r for r in gapList if r['id'].startswith('S')],"decision export")
origin = rows("Provenance")
check(len({r['name'] for r in origin})==203,"source map overlap")
pins = {"INTERPRETED-BY-REFERENCE":139,"BY-CITATION":16,"PAPER":48}
for kind,n in pins.items():
    check(sum(r['source']==kind for r in origin)==n,kind)
for r in origin:
    path,ln=r["local_location"].split(":")
    check(path in map(str,files.values()),"unexpected origin",path)
    line=Path(path).read_text().splitlines()[int(ln)-1]
    check(line.startswith(("def ","structure ","abbrev ","inductive ")) and
        r["name"].endswith("."+line.split()[1]),line,r["name"])
    if r["source"]=="INTERPRETED-BY-REFERENCE":
        check(r['old_revision']=='40fe5d30f05f304a9a5926b826bfc3337ccf9577', r['name'])
        check(0<len(r['old_name'].split())==len(r['old_location'].split())==
              len(r['source_sha256'].split()) and
              all(re.fullmatch('[a-f0-9]{64}',v) for v in r['source_sha256'].split()),r['name'])
    else:
        check(not r['old_revision'] and r['changes'],r['name'])
check({r["local_location"] for r in origin}==
    {str(p)+":"+str(i) for m,p in files.items() if (
       (m.startswith("CredProofs.Schemes.") and p.stem not in ("Layouts","Allowances"))
       or m in ("CredProofs.Model.Attempts","CredProofs.Model.Entitled"))
       for i,line in enumerate(p.read_text().splitlines(),1)
       if line.startswith(("def ","structure ","abbrev ","inductive "))},"port coverage")
print(f"SOURCE PASS {len(used)} modules, {len(packages)} package pins, 203 provenance rows")

labels=rows("Labels")
index=rows("Statements")
targets=rows("Targets")
gaps=rows("ProfileGaps")
matrix=rows("Matrix")
names={r['name'] for r in index}
check(len(index)==len(names)==87,"missing or duplicate propositions")
check(len(set(r['label'] for r in labels))==97,"duplicate label")
check(not any(r['lean_proof'] for r in labels),"premature proof name")
check(sum(r["status"]=="in scope" for r in labels)==78,"scope count")
check(sum(r["review_basis"]=="paper + proposed concrete appendix" for r in index)==26 and
      all(r["review_basis"]==("paper + proposed concrete appendix" if ".Concrete." in r["module"]
          else "paper") for r in index),"concrete interpretation markers")
check({r['label']:r['name'] for r in index if r['kind']=='named'}==
      {r['label']:r['lean_statement'] for r in labels if r['role']=='named claim' and r['status']=='in scope'},"named proposition map")
check(sum(r['kind']=="named" for r in index)==17,"expected all 17 names")
check({t["id"] for t in targets if t['id'].startswith('S') and t['id']!='S24'}=={t['id'] for t in gaps}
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
print("INDEX PASS 97 source labels, 76 obligations and boundaries, 23 concrete decisions")

with open("Audit/Sanity/Cases.tsv") as src:
    plans=list(csv.DictReader(src,delimiter="\t"))
check(len(plans)==len(index) and
      {"CredProofs.Paper."+r['name'] for r in plans}==names and
      all(r["positive_case"] and r["premise_or_boundary_to_test"] for r in plans),
      "missing or duplicate planned sanity tests")
check(all(r['status']==next(x['status'] for x in gapList if x['id']==r['id'])
          for r in gaps),"concrete boundary")
for kind,items in [('narrow',{'S08','S12','S13','S22'}),('defer',{'S06','S23'})]:
    check({t['id'] for t in targets if t['status']==kind and t['id'].startswith("S")}==items,kind)
check(all(r['draft'] for r in targets if r['status'] in {'draft','narrow','conditional'}),"unstated target")
for r in plans:
    for side,tag in [('positive','POS'),('negative','NEG')]:
        if not r[side]: continue
        file,ln=r[side].split(':')
        lines=Path(file).read_text().splitlines()
        check(lines[int(ln)-2]==f"-- {tag} {r['name']}" and lines[int(ln)-1].startswith('example'),r['name'],side)
check(sum(bool(r['negative']) for r in plans)==16,"dropped premise probes")
check({r['label'] for r in rows("LabelDelta") if r['change']=='removed'}==
    {'sec:lean-lessons','tab:audit','tab:scope-legend'},"removed labels")
check(len(rows("LabelDelta"))==100,"label delta coverage")
check({r['label'] for r in rows("LabelDelta") if r['change']!='removed'}==
      {r['label'] for r in labels},"delta missing current label")
check([r for r in gapList if r["id"].startswith("S")]==rows("GapDecisions"),"decision tables diverged")
print("SANITY LINKS PASS",len(plans),"positive and 16 negative cases. Run the separate test driver to elaborate.")

paper_labels={r["label"] for r in labels}
source_map={r["tex_file"]:r for r in rows("Sources")}
check(len(paper_labels)==97 and sum(int(v["labels"]) for v in source_map.values())==97,"paper counts")
for row in labels:
    src=source_map[row["tex_file"]]
    check(0<int(row["line"])<=int(src["lines"]),"source location",row["label"])
    if row["status"]=="gap":
        check(not row["lean_statement"],"misleading pending destination",row["label"])
check({r['label'] for r in rows("Environments")}==
      {r['label'] for r in index if r['kind']=='named'},"named inventory")
check({r['claim'] for r in rows("Bounds")}=={'S16','S17','S20','S21'},"attribution row inventory")
check({r['key'] for r in rows("Obligations")}=={f"U{i:02}" for i in range(1,29)},"role inventory")
check(len(rows("Vectors"))==0,"R7 vectors are deferred")
for m in files:
    if m.startswith("CredProofs.Paper."):
        text=files[m].read_text()
        for r in index:
            if r["module"]==m:
                line=text.splitlines()[int(r["line"])-1].replace('«','').replace('»','')
                check(r['name'].endswith('.'+line.split()[1]),'declaration location',r['name'])
print("PAPER PASS 17 named sources, 17 drafts, 4 conditional attribution rows")
