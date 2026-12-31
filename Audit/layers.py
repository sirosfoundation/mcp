"""Source and import checks for the paper-first statement checkpoint."""
import csv
import hashlib
from addition_surface import MODULES as addSurface, ROOT as addRoot
from logged_surface import SURFACE as loggedSurface, ROOT as loggedRoot
import json
from pathlib import Path
import re
import subprocess

subprocess.run(["python3", "Audit/anonymity.py"], check=True)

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
locked = {r.split("\t")[1] for r in Path("Evidence/Statements-CR9-release.sha256").read_text().splitlines()
          if r.startswith("file\tCredProofs/")}
files = {m:path for m,path in project.items() if str(path) in locked}
check(len(locked)==87 and set(map(str,files.values()))==locked, "statement files")
check(Path("CredProofs.lean").read_text().splitlines()[0] == "import CredProofs.Statements", "root")
# A second independently reviewed root. Keep the 87-module surface and
# historical registration counts separate and verify both source frontiers.
check(addSurface <= project.keys() and addSurface.isdisjoint(files), 'supplementary surface')
requestRoot = 'CredProofs.Paper.Generic.RequestScope'
requestSurface = {requestRoot}
check(requestRoot in project and requestSurface.isdisjoint(set(files) | addSurface),
      'separate request interface')
check(loggedSurface <= project.keys() and loggedSurface.isdisjoint(set(files) | addSurface | requestSurface),
      'separate attribution interface')
sourceFiles = files | {m:project[m] for m in addSurface | requestSurface | loggedSurface}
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
packages=json.loads(Path("lake-manifest.json").read_text())["packages"]
check(len(packages)==13,"package count")
for x in packages:
    d=Path(".lake/packages")/x["name"]
    check(subprocess.check_output(["git","-C",d,"rev-parse","HEAD"],text=True).strip()==x["rev"],x["name"])
    check(not subprocess.check_output(["git","-C",d,"status","--porcelain","--untracked-files=no"]),x["name"],"tracked changes")
check(appendix_counts == {'B': 47, 'C': 61, 'D': 80, 'E': 18}, "appendix anchor inventory")
for reg,n in [('Labels',100),('Claims',76),('Matrix',20),('Bounds',4),('Provenance',290),('SurfaceLemmas',0)]:
    check(len(rows(reg))==n,reg,n)
gapList=rows("PaperGaps")
check(len(gapList)==34 and {r["id"] for r in gapList}==
      {"G01","G02","G03","G04","G05","CR-1","CR-2","CR-3","CR-4","CR-5","CR-6"}|{f"S{i:02}" for i in range(1,24)}, "scope decisions")
check({r['id']:r['status'] for r in gapList if r['id'].startswith('G')}==
      dict(G01='RESOLVED',G02='INTERPRETED-BY-REFERENCE',G03='DEFER',
           G04='INTERPRETED-BY-REFERENCE',G05='RESOLVED'),"source decisions")
check({r['id']:r['status'] for r in gapList if r['id'].startswith('CR-')} ==
      {s:'RESOLVED' for s in ('CR-1','CR-2','CR-3','CR-4','CR-5','CR-6')},'reviewed decisions')
check(rows('GapDecisions')==[r for r in gapList if r['id'].startswith('S')],"decision export")
origin = rows("Provenance")
check(len({r['name'] for r in origin})==290,"source map overlap")
pins = {"INTERPRETED-BY-REFERENCE":174,"BY-CITATION":13,"PAPER":103}
for kind,n in pins.items():
    check(sum(r['source']==kind for r in origin)==n,kind)
for r in origin:
    path,ln=r["local_location"].split(":")
    check(path in map(str,files.values()),"unexpected origin",path)
    line=Path(path).read_text().splitlines()[int(ln)-1].removeprefix("noncomputable ")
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
       or m.startswith("CredProofs.Model.Tree")
       or m in ("CredProofs.Model.Attempts","CredProofs.Model.Entitled")
       or m=="CredProofs.Paper.Generic.Recovery")
       for i,line in enumerate(p.read_text().splitlines(),1)
       if line.removeprefix("noncomputable ").startswith(("def ","structure ","abbrev ","inductive "))
       and (m!="CredProofs.Paper.Generic.Recovery" or line.startswith("def multiRound "))},"port coverage")
print(f"SOURCE PASS {len(used)} modules, {len(packages)} package pins, 290 provenance rows")

labels=rows("Labels")
all_rows=rows("Statements")
index=[x for x in all_rows if x['kind'] in {'named','support'}]
interfaces=[x for x in all_rows if x['kind']=='interface']
seen=rows("declarations")
def rowkey(r):
    return r['module'],int(r['line']),r['name']
def scan():
    for m,p in sorted(files.items()):
        stack=[]
        for i,s in enumerate(p.read_text().splitlines(),1):
            match=re.match(r"^namespace (\S+)",s)
            if match: stack.append(match[1])
            if stack and s.strip()=="end "+stack[-1]: stack.pop()
            d=re.match(r"^(?:noncomputable )?(def|abbrev|structure|inductive) ([^\s(:{]+)",s)
            if d:
                yield (m,i,'.'.join(stack+[d[2]]).replace("«","").replace("»",""),d[1])
check(len(seen)==825 and len({r['name'] for r in seen})==825 and
      {rowkey(r)+(r['kind'],) for r in seen}==set(scan()),"full source declaration index")
provider_goals={"CredProofs.Schemes.Provider."+k+"Decomposes" for k in ("ps","bbs","sharp")}
check({r['name'] for r in all_rows if r['module'].startswith("CredProofs.Schemes.")}==provider_goals and
      all(r['kind']=="support" and r['module'].startswith("CredProofs.Schemes.Registration.")
          for r in all_rows if r['name'] in provider_goals),"registration support goals")
check(len(all_rows)==132 and len(interfaces)==21 and
      {rowkey(r) for r in all_rows}=={rowkey(r) for r in seen if r['module'].startswith("CredProofs.Paper.") or r["name"] in provider_goals},
      "incomplete paper declaration index")
check(all(r['name'].startswith(("CredProofs.Paper.Def.","CredProofs.Paper.Reuse.")) and
          r['status']=="unreviewed" and r["review_basis"]=="paper" for r in interfaces),
      "interface vocabulary")
print(f"REGISTRY PASS {len(seen)} source declarations, {len(interfaces)} paper interfaces")
targets=rows("Targets")
gaps=rows("ProfileGaps")
matrix=rows("Matrix")
names={r['name'] for r in index}
check(len(index)==len(names)==111,"missing or duplicate propositions")
check(len(set(r['label'] for r in labels))==100,"duplicate label")
check(not any(r['lean_proof'] for r in labels),"premature proof name")
check(sum(r["status"]=="in scope" for r in labels)==78 and
      any(r['label']=='app:bridge' and r['status']=='in scope' and
          r['lean_statement']=='CredProofs.Paper.Lem.bridgeKnowledge' for r in labels),
      "scope count and R3 F14 bridge")
check(sum(r["review_basis"]=="paper + proposed concrete appendix" for r in index)==40 and
      all(r["review_basis"]==("paper + proposed concrete appendix" if ".Concrete." in r["module"] or r["name"] in provider_goals
          else "paper") for r in index),"concrete interpretation markers")
check({r['label']:r['name'] for r in index if r['kind']=='named'}==
      {r['label']:r['lean_statement'] for r in labels if r['role']=='named claim' and r['status']=='in scope'},"named proposition map")
check(sum(r['kind']=="named" for r in index)==17,"expected all 17 names")
check({t["id"] for t in targets if t['id'].startswith('S') and t['id']!='S24'}=={t['id'] for t in gaps}
      =={f"S{i:02}" for i in range(1,24)}, "profile gaps")
check({r['id'] for r in targets}=={r['id'] for r in rows("Claims")} and len(targets)==76,"target inventory")
for r in all_rows:
    check(r['claims'].split() and set(r['claims'].split())==
          {t['id'] for t in targets if r['name'] in t['draft'].split()},r['name'],"claim crosswalk")
for r in index:
    path=files[r['module']]
    check(r['status']=='unreviewed',r["name"],"unexpected freeze")
    check(re.search(r'^def .* : Prop :=',path.read_text().splitlines()[int(r['line'])-1]),r["name"],"source line")
expected={(m,i) for m,p in files.items() if m.startswith("CredProofs.Paper.")
    for i,line in enumerate(p.read_text().splitlines(),1) if re.search(r'^def .* : Prop :=',line)}
check(len(expected)==108,"original paper proposition coverage")
expected |= {(m,i) for m,p in files.items() if m.startswith("CredProofs.Schemes.Registration.")
             for i,line in enumerate(p.read_text().splitlines(),1)
             if re.fullmatch(r'def Provider\.(ps|bbs|sharp)Decomposes : Prop :=',line)}
check(expected=={(r["module"],int(r["line"])) for r in index},"unindexed draft")
ops="compose addPredicate replaceCore replacePredicate removePredicate".split()
props="completeness knowledge issuance privacy".split()
check({(r['operation'],r['property']) for r in matrix}=={(o,p) for o in ops for p in props},"incomplete matrix")
check(all(r['decision']=='draft' and r['conjuncts'] for r in matrix),"matrix status")
print("INDEX PASS 100 source labels, 76 obligations and boundaries, 23 concrete decisions")

with open("Audit/Sanity/Cases.tsv") as src:
    plans=list(csv.DictReader(src,delimiter="\t"))
check(len(plans)==len(index) and
      {("CredProofs." if r['name'].startswith("Schemes.Provider.") else "CredProofs.Paper.")+r['name'] for r in plans}==names and
      all(r["positive_case"] and r["premise_or_boundary_to_test"] for r in plans),
      "missing or duplicate planned sanity tests")
check(all(r['status']==next(x['status'] for x in gapList if x['id']==r['id'])
          for r in gaps),"concrete boundary")
for kind,items in [('narrow',{'S08','S12','S13','S22'}),('defer',{'S06','S23'})]:
    check({t['id'] for t in targets if t['status']==kind and t['id'].startswith("S")}==items,kind)
check(all(r['draft'] for r in targets if r['status'] in {'draft','narrow','conditional'}),"unstated target")
check(any(r['id']=='S06' and r['status']=='defer' and
          r['draft']=='CredProofs.Paper.Layout.intervals'
          for r in targets),"eligibility truth table only, all D.A presentation claims deferred")
check("CredProofs.Paper.Layout.eligible" not in names,"D.A statement beyond the approved truth table")
rowchecks = Path("Audit/Sanity/RowChecks.lean").read_text()
check(re.findall(r"^-- ROW (\w+)\nexample : premises% \(fun h : Prop.afterShows =>",
                 rowchecks,re.M)==["BBS","keyed","multiple"],"three further full premise checks")
check("h (r 1) Profile.ps b 2 1" in Path("Audit/Sanity/Attribution.lean").read_text() and
      all("Profile."+p+" budget" in rowchecks for p in ["bbs","keyed","multiple"]),
      "distinct profiles")
for r in plans:
    for side,tag in [('positive','POS'),('negative','NEG')]:
        if not r[side]: continue
        file,ln=r[side].split(':')
        lines=Path(file).read_text().splitlines()
        check(lines[int(ln)-2]==f"-- {tag} {r['name']}" and lines[int(ln)-1].startswith('example'),r['name'],side)
neg={r["name"] for r in plans if r["negative"]}
check(len(neg)==16 and {r["name"].removeprefix("CredProofs.Paper.") for r in index
    if r["kind"]=="named"}-neg=={"Prop.bit","Prop.flag"},"dropped premise probes")
check("-- C17 NEG Th.replay" in Path("Audit/Sanity/Attribution.lean").read_text(),
      "singleton incompatibility boundary")
check({r['label'] for r in rows("LabelDelta") if r['change']=='removed'}==
    {'sec:public-cores'},"removed labels")
check(len(rows("LabelDelta"))==100,"label delta coverage")
# Keep the historical comparison and chain the current inventory to its endpoint.
previous={r["label"]:r for r in rows("LabelDelta") if r["change"]!="removed"}
current=rows("LabelDelta-e7bf661")
check(len(previous)==99 and len(current)==100 and
      {r["label"] for r in current}=={r["label"] for r in labels}==
      set(previous)|{"tab:notation"}, "paper label inventories")
check({r["label"] for r in current if r["change"]=="added"}=={"tab:notation"} and
      {r["label"] for r in current if r["change"]=="changed"}==
      {"sec:intro","sec:preliminaries","sec:models","sec:contract","sec:core","app:proofs"} and
      sum(r["change"]=="same" for r in current)==93, "current label delta")
for r in current:
    old=previous.get(r["label"], {})
    check(r["prior"]==old.get("current","") and r["prior_sha256"]==old.get("current_sha256","")
          and r["current"] and re.fullmatch("[a-f0-9]{64}",r["current_sha256"])
          and (r["change"]=="same")==(r["prior_sha256"]==r["current_sha256"]),
          "current span or digest", r["label"])
previous={r["label"]:r for r in current}
latest=rows("LabelDelta-7389141")
check(len(latest)==100 and {r["label"] for r in latest}==set(previous) and
      {r["label"] for r in latest if r["change"]=="changed"}==
      {"sec:contract","sec:predicates","sec:composition-contract","sec:replacement","sec:component-reuse"}
      and sum(r["change"]=="same" for r in latest)==95, "release label delta")
for r in latest:
    old=previous[r["label"]]
    check(r["prior"]==old["current"] and r["prior_sha256"]==old["current_sha256"]
          and r["current"] and re.fullmatch("[a-f0-9]{64}",r["current_sha256"])
          and (r["change"]=="same")== (r["prior_sha256"]==r["current_sha256"]),
          "release span or digest", r["label"])
check([r for r in gapList if r["id"].startswith("S")]==rows("GapDecisions"),"decision tables diverged")
print("SANITY LINKS PASS",len(plans),"positive and 16 primary negative cases plus the C17 singleton. Run the separate test driver to elaborate.")

paper_labels={r["label"] for r in labels}
check(sum(r['change']=='changed' for r in rows('LabelDelta'))==58,'paper change count')
deltas={r['label']:r for r in rows("LabelDelta")}
check({r['label'] for r in rows("Environments") if deltas[r['label']]['change']=='changed'}==
      {'th:complete','th:knowledge','th:issue','th:direct-privacy','th:multiuser','prop:bit','prop:flag'},
      'named environment comparison')
check(all(set(r['labels'].split()) <= paper_labels for r in rows("Claims")), 'stale claim label')
check(all((r['prior_sha256']==r['current_sha256'])==(r['change']=='same') for r in deltas.values()),
      'label digest status')
check({k for k,r in deltas.items() if r['change']=='added'}==
      {'app:proofs','app:proofs-sec4','app:proofs-sec5','app:proofs-sec6'},'added labels')
check(sum(r['change']=='changed' and r['scope']=='in scope' for r in deltas.values())==47,
      'in-scope change count')
check(all(r['change'] in {'added','removed','same','changed'} and
          (not r['prior_sha256'] and not r['prior'] if r['change']=='added'
           else r['prior'] and re.fullmatch('[a-f0-9]{64}',r['prior_sha256'])) and
          (not r['current_sha256'] and not r['current'] if r['change']=='removed'
           else r['current'] and re.fullmatch('[a-f0-9]{64}',r['current_sha256']))
          for r in deltas.values()), 'invalid source digests')
check(len({(r['tex_file'],r['line']) for r in labels})==99,'source positions')
check(all('Th.history => h.'+k+' held' in Path('Audit/Sanity/OracleTests.lean').read_text()
          for k in ['1','2']), 'both history cases')
source_map={r["tex_file"]:r for r in rows("Sources")}
check(len(paper_labels)==100 and sum(int(v["labels"]) for v in source_map.values())==100,"paper counts")
for row in labels:
    src=source_map[row["tex_file"]]
    check(0<int(row["line"])<=int(src["lines"]),"source location",row["label"])
    if row["status"]=="gap":
        check(not row["lean_statement"],"misleading pending destination",row["label"])
check({r['label'] for r in rows("Environments")}==
      {r['label'] for r in index if r['kind']=='named'},"named inventory")
check({r['claim'] for r in rows("Bounds")}=={'S16','S17','S20','S21'},"attribution row inventory")
check({r['key'] for r in rows("Obligations")}=={f"U{i:02}" for i in range(1,34)},"role inventory")
check(len(rows("Vectors"))==0,"R7 vectors are deferred")
for m in files:
    if m.startswith("CredProofs.Paper."):
        text=files[m].read_text()
        for r in index:
            if r["module"]==m:
                line=text.splitlines()[int(r["line"])-1].replace('«','').replace('»','')
                check(r['name'].endswith('.'+line.split()[1]),'declaration location',r['name'])
print("PAPER PASS 17 named sources, 17 drafts, 4 conditional attribution rows")

# Frozen checks above apply to exactly the statements closure. Separately
# account for every other source file, including shared import-only modules.
proofs=rows('Proofs')
byStatement={r['name']:r for r in index}
check(len(proofs)==len({r['statement'] for r in proofs})==111 and
      {r['statement'] for r in proofs}=={r['name'] for r in index if r['kind']!='interface'},
      'all paper statements')
check(all((r['section']=='VII')==('.Concrete.' in byStatement[r['statement']]['module'] or r['statement'] in provider_goals) for r in proofs),
      'concrete statements of Section VII')
check(sum(r['section']=='IV' for r in proofs)==34 and sum(r['section']=='VI' for r in proofs)==24 and
      sum(r['section']=='V' for r in proofs)==13 and sum(r['section']=='VII' for r in proofs)==40, 'section counts')
proven={r['statement'] for r in proofs}
check(all('CredProofs.Paper.'+name in proven for r in rows("Matrix") for name in r["conjuncts"].split()),
      'matrix proofs')
for row in proofs:
    x=byStatement[row['statement']]
    check((x['kind']=='named')==(row['registry']!='-'),x['name'],'headline')
    expected=x['name'].replace('CredProofs.Paper.','CredProofs.Proved.')
    check(row['registry'] in {'-',expected},'registry name',x['name'])
    path,ln=row['location'].split(':')
    name=row['theorem']
    check(path==name.rsplit('.',1)[0].replace('.','/')+'.lean',path,name)
    check(Path(path).read_text().splitlines()[int(ln)-1].startswith('theorem '+name.split('.')[-1]+' : '),
          name,'proof location')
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
root='CredProofs.Results.V'
linked=closure(root)
full=closure('CredProofs.Results.Concrete')
check(closure('CredProofs.Results.VII')<=full,'all conditional proofs still reached')
def checkedInputs(path, digest, count):
    data = Path(path).read_bytes()
    check(hashlib.sha256(data).hexdigest()==digest, path, 'manifest')
    entries = [x.split('  ') for x in data.decode().splitlines()]
    check(len(entries)==len({p for h,p in entries})==count, path, 'input count')
    for h,p in entries:
        check(hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p,'input digest')
    return {p[:-5].replace('/', '.') for h,p in entries if p.startswith('CredProofs/')}
base = checkedInputs('Evidence/CR9Inputs.sha256',
    'aefe7b1daeb4d40327994e925593afa1c1d767a7eb8e4180f64fdc46dabbb58a',485)
added = closure('CredProofs.Theory.Append.All')
check(used | full==base and len(base)==480,'baseline coverage')
prior = checkedInputs('Evidence/CR10Inputs.sha256',
    '7d7f8ccb791f5b7085ab4c97b12b818a880c1616846fe305237c13f0aabc3c3d',502)
check(base | added == prior and len(prior)==497,'exact CR-10 coverage')
requests = checkedInputs('Evidence/RequestInputs.sha256',
    '362e5b05fe8e511fb9664e01387f0a506b34eeaa012e92094e1dcc58e7c916dd',507)
companion = closure('CredProofs.Results.Requests')
check(companion - prior == requestSurface | {'CredProofs.Results.Requests',
    'CredProofs.Theory.Requests.CR10Scoped', 'CredProofs.Theory.Requests.CR10Domain',
    'CredProofs.Theory.Requests.CR10Review'}, 'request module set')
check(all(layer(n) not in {'3','c','d'} for n in companion), 'concrete dependency')
check(prior | companion == requests and len(requests)==502, 'complete request input coverage')
logged = closure('CredProofs.Results.LoggedRecovery')
check(companion <= logged and logged - requests == loggedSurface | {
    'CredProofs.Results.LoggedRecovery', 'CredProofs.Theory.Attribution.CR10LogCheck',
    'CredProofs.Theory.Attribution.CR10AttributionTransfer'}, 'logged module set')
check(all(layer(n) not in {'3','c','d'} for n in logged), 'concrete attribution dependency')
# Keep the entire sealed parent exact. The additional application is a disjoint input
# manifest. No parent module can import it and each extra file must be on its root path.
parent = checkedInputs('Evidence/LoggedInputs.sha256',
    '028434ca4c0197ee8b002c3529aec726f4e4edf21f54ee632d360d2461d6ba8a',513)
check(requests | logged == parent and len(parent) == 508, 'complete logged input coverage')
route = checkedInputs('Evidence/RouteInputs.sha256',
    '6e97d3159eadefb11dd329ce21f98312b098e9b0c7f6050dfba9435a57792b4f',10)
check(len(route)==10 and parent.isdisjoint(route) and parent | route == set(project),
      'complete disjoint inventory')
check(all(n.startswith('CredProofs.Applied.') for n in route), 'route layer')
check(closure('CredProofs.Applied.OverlapReuse') - parent == route, 'route coverage')
check(all(closure(n) <= parent for n in parent), 'parent independence')
print('ROUTE PASS 508 sealed submodules plus the parent root and 10 attached application modules')
print('LOGGED PASS 3 statement modules and 3 proof modules, 507 unchanged inputs')
print('REQUESTS PASS 1 statement module and 4 implementation and test modules, 502 unchanged inputs')
check(len(added-base)==17 and addSurface<=added and
      all(layer(n) not in {'3','c','d','e'} for n in added),'supplement boundaries')
check(all(m.startswith('CredProofs.Theory.Append.') for m in added-base-addSurface),'new proof module')
print('SUPPLEMENT PASS 5 statement modules, 12 theory modules, 485 unchanged build inputs')
check(linked<=full,'all generic results still reached')
for m in project:
    if layer(m)=='d':
        check(all(layer(n) not in {'g','b','c','e'} for n in closure(m)),m,'security boundary')
check(all(layer(n) not in {'3','c'} for n in linked),'no concrete dependencies in generic results')
print(f"THEORY PASS {len(proofs)} results, {len(project)-len(sourceFiles)} proof and support modules")
