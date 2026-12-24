from pathlib import Path
import csv, subprocess, tempfile
from hashlib import sha256
import sys
import json

# Compare the two already built layouts in a new Lean process. Use the same
# complete expression encoding as the statement manifest on both sides.
def require(x, *msg):
    if not x:
        raise SystemExit("FAIL " + " ".join(map(str, msg)))

control=Path(sys.argv[1]).resolve()
with open('Evidence/Move.tsv',newline='') as f:
    rows=list(csv.DictReader(f, delimiter='\t'))
old_objects=control/'compiled'
new_objects=Path('.lake/build/lib/lean')
indices={'IV','V','VI','VII','Concrete'}
before={x['original'].split('.')[-1] for x in rows}
require(len(rows)==51 and len(before)==51 and indices<=before,'module list')
require({x.stem for x in (control/'baseline').glob('*.lean')}==before,'original set')
require({x.stem for x in Path('CredProofs/Applied').glob('*.lean')}==before-indices,'application set')
require({x.stem for x in Path('CredProofs/Results').glob('*.lean')}==indices,'index set')
for row in rows:
    mod=row['original'].split('.')[-1]
    require(row['original']=='CredProofs.Results.'+mod,'old path')
    require(row['current']==('CredProofs.Results.' if mod in indices else 'CredProofs.Applied.')+mod,'new path')
    old=(control/'baseline'/(mod+'.lean')).read_bytes()
    new=Path(row['current'].replace('.','/')+'.lean').read_bytes()
    require(sha256(old).hexdigest()==row['before'] and sha256(new).hexdigest()==row['after'],mod,'source digests')

manifest=Path("Evidence/Relocation.tsv")
digest=sha256(manifest.read_bytes()).hexdigest()
require(Path('Evidence/Relocation.sha256').read_text()==digest+"  Evidence/Relocation.tsv\n",'list digest')
with manifest.open(newline="") as src:
    expected=list(csv.DictReader(src,delimiter='\t'))
require(len(expected)==490,'control declaration count')
moves=sorted(before-indices,key=lambda x:(-len(x),x))
def relocate(s):
    for k in moves:
        a,b='CredProofs.Results.'+k,'CredProofs.Applied.'+k
        s=s.replace(a,b).replace(a.replace('.','_'),b.replace('.','_'))
    return s
want={}
targets=set()
for pair in expected:
    old,new=pair['original'],pair['current']
    require(pair['module'] in before and old not in want and new not in targets,'bijection',old,new)
    require(new==relocate(old),'unapproved edit',old,new)
    want[old]=(pair['module'],new)
    targets.add(new)

encoder=Path('Audit/Freeze.lean').read_text().split('namespace StatementInventory\n')[1].split('run_meta do')[0]
require(encoder.count("def name : Name → Json")==1,'name encoder')
script="""import Lean
open Lean
def moved : List String := """+json.dumps(moves)+"""

def segment (s : String) : String :=
  if s.contains "CredProofs_Results_" || s.contains "CredProofs.Results." then
    moved.foldl (fun x m =>
      (x.replace ("CredProofs_Results_" ++ m) ("CredProofs_Applied_" ++ m)).replace
        ("CredProofs.Results." ++ m) ("CredProofs.Applied." ++ m)) s
  else s

def translate : Name → Name
  | .anonymous => .anonymous
  | .num p k => .num (translate p) k
  | .str p s =>
    let q := translate p
    if moved.contains s then
      match q with
      | .str (.str a "CredProofs") "Results" => .str (.str (.str a "CredProofs") "Applied") s
      | _ => .str q s
    else .str q (segment s)
"""
# A local notation parser quotes its own declared name inside the value.
# Decode only explicit Name expressions. Keep the exact constructor spine,
# numeral representation and instance argument. Never rewrite a bare string.
script+=r"""
def quoteName : Expr → Option (Name × Expr)
  | e@(.const k _) =>
    if k == `Lean.Name.anonymous then some (.anonymous,e) else none
  | .app (.app op@(.const k _) p) (.lit (.strVal s)) => do
    guard (k == `Lean.Name.mkStr)
    let (n,w) ← quoteName p
    let a := Name.str n s
    let .str _ v := translate a | none
    let w' := match n,w with
      | .str (.str _ "CredProofs") "Results", .app fn (.lit (.strVal "Results")) =>
        if moved.contains s then Expr.app fn (.lit (.strVal "Applied")) else w
      | _,_ => w
    return (a,.app (.app op w') (.lit (.strVal v)))
  | .app (.app op@(.const k _) p) v@(.app (.app (.app (.const co _) (.const ty _)) (.lit (.natVal i))) _) => do
    guard (k == `Lean.Name.mkNum && co == `OfNat.ofNat && ty == `Nat)
    let (n,w) ← quoteName p
    return (.num n i,.app (.app op w) v)
  | _ => none

def mapQuoted (declared : NameSet) : Expr → Expr × Nat
  | e@(.app f a) =>
    if e.isAppOf `Lean.Name.mkStr || e.isAppOf `Lean.Name.mkNum then
      match quoteName e with
      | some (n,r) =>
        if declared.contains n && n != translate n then
          match quoteName r with
          | some (m,_) => if m == translate n then (r,1) else (e,0)
          | none => (e,0)
        else (e,0)
      | none => (e,0)
    else
      let (x,i) := mapQuoted declared f
      let (y,j) := mapQuoted declared a
      (.app x y,i+j)
  | .forallE n t b bi =>
    let (x,i) := mapQuoted declared t
    let (y,j) := mapQuoted declared b
    (.forallE n x y bi,i+j)
  | .lam n t b bi =>
    let (x,i) := mapQuoted declared t
    let (y,j) := mapQuoted declared b
    (.lam n x y bi,i+j)
  | .letE n t v b dep =>
    let (x,i) := mapQuoted declared t
    let (y,j) := mapQuoted declared v
    let (z,k) := mapQuoted declared b
    (.letE n x y z dep,i+j+k)
  | .mdata md a =>
    let (x,i) := mapQuoted declared a
    (.mdata md x,i)
  | .proj n j a =>
    let (x,i) := mapQuoted declared a
    (.proj n j x,i)
  | e => (e,0)
"""
for side in ('Before','After'):
    enc=encoder
    if side=='Before':
        enc=enc.replace('name : Name → Json','rawName : Name → Json').replace('[name p, toJson','[rawName p, toJson')
        enc=enc.replace('def names (ns','def name (n : Name) : Json := rawName (translate n)\n\ndef names (ns')
        enc=enc.replace('def body :', 'def body (declared : NameSet) :').replace('term d.value','term (mapQuoted declared d.value).1')
    script+='\nnamespace '+side+'\n'+enc+"""
def encode """+("(declared : NameSet) " if side=='Before' else "")+"""(d : ConstantInfo) : String × String :=
  ((tree "decl" [name d.name,names d.levelParams,term d.type]).compress,(body """+("declared " if side=='Before' else "")+"""d).compress)
end """+side+'\n'
script+="""
def checked (p : String × String) : IO Unit := do
  for s in [p.1,p.2] do
    if s.contains "FORBIDDEN" || s.contains "UNSUPPORTED_SYNTAX" then
      throw (IO.userError "unsupported encoding")

def main (args : List String) : IO Unit := do
  let [original,base] := args | throw (IO.userError "two object directories needed")
  let mut total := 0
  let mut changes := 0
  let mut names := 0
  let mut types := 0
  let mut bodies := 0
  let mut declared : NameSet := {}
  for m in moved ++ ["IV","V","VI","VII","Concrete"] do
    let (a,_) ← readModuleData (System.FilePath.mk original / (m ++ ".olean"))
    for d in a.constants do
      if declared.contains d.name then throw (IO.userError "duplicate in control")
      declared := declared.insert d.name
  for m in moved ++ ["IV","V","VI","VII","Concrete"] do
    let dest := if moved.contains m then "Applied" else "Results"
    let (a,_) ← readModuleData (System.FilePath.mk original / (m ++ ".olean"))
    let (b,_) ← readModuleData (System.FilePath.mk base / "CredProofs" / dest / (m ++ ".olean"))
    let mut quotations := 0
    let mut touched := 0
    let mut store : NameMap ConstantInfo := {}
    for d in b.constants do
      if store.contains d.name then throw (IO.userError "duplicate in target")
      store := store.insert d.name d
    for d in a.constants do
      total := total+1
      let n := translate d.name
      if d.name != n then names := names+1
      let some e := store.find? n | throw (IO.userError s!"missing {n}")
      store := store.erase n
      IO.println s!"PAIR\\t{m}\\t{d.name}\\t{e.name}"
      if d.isUnsafe || d.isAxiom || e.isUnsafe || e.isAxiom then throw (IO.userError s!"unsafe {n}")
      let old := Before.encode declared d
      let new := After.encode e
      checked old
      checked new
      if !Expr.equal d.type e.type then types := types+1
      if let some v := d.value? true then
        let k := (mapQuoted declared v).2
        quotations := quotations+k
        if k != 0 then touched := touched+1
        if let some w := e.value? true then
          if !Expr.equal v w then bodies := bodies+1
      if old != new then
        IO.println s!"DIFFER {n} type={old.1 != new.1} value={old.2 != new.2}"
        changes := changes+1
    for (n,_) in store do
      IO.println s!"ADDED {n}"
      changes := changes+1
    IO.println s!"CHECKED {m} {a.constants.size} {b.constants.size} {touched} {quotations}"
  IO.println s!"TOTAL {total} mapped={names} rawTypes={types} rawBodies={bodies} unmatched={changes}"
  if changes != 0 then throw (IO.userError "relocation mismatch")
"""
with tempfile.TemporaryDirectory(dir='.lake') as tmp:
    lean=Path(tmp)/'Move.lean'
    lean.write_text(script)
    report=subprocess.run(['lake','env','lean','-j4','-DwarningAsError=true','--run',str(lean),str(old_objects),str(new_objects)],text=True,stdout=subprocess.PIPE)
    inventory=[]
    for line in report.stdout.splitlines():
        if line.startswith("PAIR\t"):
            _,m,a,b=line.split('\t')
            require(a in want and want.pop(a)==(m,b) and b in targets,'unexpected pair',m,a,b)
            targets.remove(b)
        else:
            if line.startswith("CHECKED "):
                inventory.append("\t".join(line.split()[1:]))
            print(line)
    report.check_returncode()
    require(not want and not targets,'unmatched declarations',len(want),len(targets))
    counts=Path("Evidence/QuotedNames.tsv")
    if counts.exists():
        require(counts.read_text().splitlines()[1:]==inventory,'quoted name inventory')
    print("Bijection and structural equality verified",len(expected),digest)
