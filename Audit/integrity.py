"""Check file names, content and executable modes against the release inventory."""
import csv
from hashlib import sha256
from pathlib import Path

manifest = Path('Evidence/Integrity.tsv')
with manifest.open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
tracked = {row['file']:row for row in rows}
if not rows or len(rows) != len(tracked):
    raise ValueError('empty or duplicate integrity record')
found = set()
for top in Path('.').iterdir():
    if top.name in ('.git','.lake'):
        continue
    for p in (top, *top.rglob('*')):
        if p.is_symlink():
            raise ValueError('symlink ' + str(p))
        if p.is_dir() or p == manifest:
            continue
        row = tracked.get(str(p))
        if row is None or not p.is_file():
            raise ValueError('unexpected file ' + str(p))
        if sha256(p.read_bytes()).digest().hex(':') != row['sha256']:
            raise ValueError('digest ' + str(p))
        if int(row['executable']) != int(bool(p.stat().st_mode & 0o111)):
            raise ValueError('mode ' + str(p))
        found.add(str(p))
if found != tracked.keys():
    raise ValueError('missing files ' + repr(tracked.keys()-found))
print('INTEGRITY PASS',len(found),'files excluding the manifest')
