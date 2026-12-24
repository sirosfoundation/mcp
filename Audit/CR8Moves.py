"""Check source moves against the evidence recut. Run in a Git checkout."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import csv
import re
import subprocess

base = "e6f8c5e0a9d2799ff9ac4a52c249f216ec85ed5c"
def require(ok, *info):
    if not ok:
        raise SystemExit("CR8 MOVE FAIL " + " ".join(map(str,info)))

@lru_cache(None)
def original(f):
    return subprocess.check_output(["git","show",base+":"+str(f)]).decode()

def filename(stem):
    return Path("CredProofs", stem.replace(".","/")+".lean")

def block(text, ident):
    # Include every line of a declaration up to the next top-level item.
    decl = r"(?m)^(?:noncomputable )?(?:def|theorem|abbrev|structure|inductive) "
    matches = list(re.finditer(decl + re.escape(ident) + r"(?=[ :({\[])",text))
    require(len(matches)==1, ident, len(matches))
    start=matches[0].start()
    end=re.search(r"(?m)^\S",text[text.index("\n",start):])
    require(end, ident,"end")
    return text[:start].count("\n")+1, text[start:text.index("\n",start)+end.start()].rstrip()

def compare(row):
    x=filename(row['old_module'])
    y=filename(row['new_module'])
    i,a=block(original(x),row['old_token'])
    j,b=block(y.read_text(),row['new_token'])
    require(row['old_location']==str(x)+":"+str(i) and row['new_location']==str(y)+":"+str(j),
            row['old_name'],"location")
    require(row['old_name'].endswith("."+row["old_token"]) and
            row['new_name'].endswith("."+row["new_token"]),row['new_name'],"identifier")
    require(a.replace(" "+row["old_token"]," "+row["new_token"],1)==b,
            row["old_name"],row["new_name"],"body")
    require(sha256(a.encode()).hexdigest()==row["sha256"],row['old_name'],"source digest")

def main():
    with Path("Evidence/CR8Moves.tsv").open() as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    require(len(rows)==len({r["old_name"] for r in rows})==len({r["new_name"] for r in rows})==33,
            "move count")
    for row in rows:
        compare(row)
    src=original(filename("Schemes.Provider"))
    end="end Provider"
    verbatim=src[src.index("/-- §VII.B–C."):src.index(end+"\n")+len(end)]
    require(verbatim in Path("Audit/CR8Equivalence.lean").read_text(),"old provider")
    for mod,count in (("SharpLinear",2),("BbsRead",1),("FamilyTape",1),("SharpDisplay",1)):
        f=filename("Security.Concrete."+mod)
        require(f.read_text().count("commits_unfold,Relations.commitments")==count,f,"neutral rule")
    for mod in ("Applied.RegisteredRows",):
        f=filename(mod)
        require(original(f)==f.read_text(),f,"row text")
    print("CR8 MOVES PASS",len(rows),"declarations, four row texts, original registration and five shared uses")

if __name__=="__main__":
    main()
