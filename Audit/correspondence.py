"""Check source anchors and supporting declarations, independently of prose review."""
from collections import Counter
import csv
from pathlib import Path
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


def rows(name):
    with open('Evidence/' + name + '.tsv', encoding='utf-8', newline='') as f:
        xs = list(csv.DictReader(f, delimiter='\t'))
        require(all(None not in row and all(row.values()) for row in xs), 'empty field ' + name)
        return xs


def keyed(name, field):
    data = rows(name)
    index = {x[field]:x for x in data}
    require(len(data) == len(index), 'duplicate key in ' + name)
    return index


def sources(path):
    return {a[3]:(a[1:3], int(a[4]), int(a[5]), sorted(a[6:]))
            for line in path.read_text().splitlines() if (a := line.split('\t'))[0] == 'DECL'}


out = Path(sys.argv[1])
decl, route = sources(out/'Scan.tsv'), sources(out/'Route.tsv')
require(len(route) == 3010 and all(decl.get(k) == v for k,v in route.items()), 'standalone P1 graph')
roots = keyed('Roots', 'name')
results = keyed('Results','id')
paper = keyed('Headlines','label')
review = keyed('Correspondence','claim')
require(len(paper) == 18 and review.keys() - paper.keys() == {
    'opening-transfer','opening-numeric','route-A','honest-attachment','issuance-support',
    'three-cores','held-privacy','implementation','asymptotics'} and paper.keys() <= review.keys(), 'paper claims')
require(len(results) == 162 and Counter(r['role'] for r in results.values()) ==
        {'P0 registration':106,'addition':12,'request':7,'regression':7,'attribution':4,
         'P1 thm':17,'P1 data':2,'Application':7}, 'result counts')


def span(n):
    (m, _), start, end, _ = decl[n]
    filename = m.replace('.', '/') + '.lean'
    require(0 < start <= end <= len(Path(filename).read_text().splitlines()), n)
    return f'{filename}:{start}-{end}'


for i, r in results.items():
    for key,anchor in [('statement','statement_location'),('declaration','location'),('alias','alias_location')]:
        n = r[key]
        if n == '-':
            require(key == 'alias' and r[anchor] == '-', i)
        else:
            require(n in roots and span(n) == r[anchor], i + '/' + n)
    require(decl[r['declaration']][0][1] == r['kind'], i)
    require((Path('Audit')/r['evidence'].split(' / ')[1]).is_file(), i)
    if r['label'] != '-':
        require(i in paper[r['label']]['evidence_ids'].split(), i)

def matches(x):
    return x['statement'], x['theorem'], x['registry']

def catalog(r):
    return r['statement'] if r['statement'] != r['declaration'] else '-', r['declaration'], r['alias']

require({matches(x) for x in rows('Proofs')} ==
        {catalog(r) for r in results.values() if r['role']=='P0 registration'}, 'P0 index')
for x in rows('CR10Links'):
    require(matches(x) == catalog(results[x['id']]), x['id'])
for label,r in review.items():
    require(r['mechanization'] in {'Direct theorem','Derived corollary','Mathematical argument','External obligation'}, label)
    require(r['correspondence'] in {'Verified','Requires qualification','Requires correction','Pending'}, label)
    require(set(r['evidence_ids'].split()) <= results.keys(), label)
    if r['mechanization'] == 'Derived corollary':
        require(r['remaining_inference'] != '-', label)
    if label in paper:
        require(paper[label]['manuscript'] == r['manuscript'], label)
        require(all(results[k]['label'] == label for k in paper[label]['evidence_ids'].split()), label)
        require(any(results[k]['kind']=='thm' for k in r['evidence_ids'].split()), label)
require(set('S9 S10 S11'.split()) <= set(review['th:route-b']['evidence_ids'].split()), 'independent setup')
require(set('ROM.OverlapReuse.ps ROM.OverlapReuse.bbs'.split()) <=
        set(review['prop:rom-route-b']['evidence_ids'].split()), 'logical oracle')
require(Counter(review[k]['mechanization'] for k in paper) == {'Direct theorem':15,'Derived corollary':3},
        'classification inventory')
links = rows('PaperLinks')
require(Counter(x['macro'] for x in links) == {'mcpproof':272,'routeproof':28,'auditproof':14}, 'link count')
require(len({x['target'] for x in links}) == 190, 'unique targets')
require(len(rows('Manuscript')) == 22, 'paper files')
for r in links:
    p, ln = r['target'].split(':')
    i = int(ln)
    lines = Path(p).read_text().splitlines()
    require(0 < i <= len(lines) and lines[i-1].strip(), r['target'])
    if r['macro']=='auditproof':
        require(p.startswith('Audit/') and r['reference']=='audit' and r['location']==r['target'], p)
        continue
    n = r['reference']
    require(n in roots and span(n) == r['location'] and r['location'].split(':')[0] == p, n)
    _, start, end, _ = decl[n]
    if r['anchor'] == 'docstring':
        require(i+1 == start and lines[i-1].startswith('/--') and lines[i-1].endswith('-/'), n)
    else:
        require(r['anchor'] == 'declaration' and start <= i <= end, n)
    require((r['edition']=='P1') == (r['macro']=='routeproof') == (n in route and
            n.startswith(('CredProofs.Applied.Route','CredProofs.Applied.OverlapReuse'))), n)
require({x['reference'] for x in links if x['anchor']=='docstring'} ==
        {'CredProofs.Model.Replay.Words','CredProofs.Model.Replay.find'}, 'doc anchors')
require('CredProofs.Paper.Reuse.cell' in roots and 'CredProofs.Theory.Reuse.Matrix.reuse_case' in roots, 'matrix')
edits = rows('MatrixReview')
baseline = rows('AdditionMatrix')
require(len(edits) == len(baseline) == 20, 'matrix evidence')
for r, a in zip(edits, baseline):
    op, prop = r['operation'], r['property']
    require((op,prop,r['route'],r['scope']) == (a['operation'],a['property'],a['retained_route'],a['scope']), op)
    for k in ('statement','proof'):
        path,ln = r[k].split(':')
        require(Path(path).read_text().splitlines()[int(ln)-1].startswith(f'  | .{op}, .{prop} =>'), (op,prop,k))
    if op=='removePredicate' and prop in ('knowledge','issuance'):
        require(r['route']=='Requalify', prop)

flagged = {(x['manuscript'],x['target']):x['correspondence'] for x in links if x['correspondence']!='Verified'}
reviewed = rows('LinkReview')
require(len(flagged)==len(reviewed)==8, 'link review coverage')
for row in reviewed:
    pair = row['manuscript'], row['current']
    state = 'Requires correction' if row['priority']=='Correction' else 'Requires qualification'
    require(flagged[pair]==state, pair)
    path,ln = row['recommended'].split(':')
    require(Path(path).read_text().splitlines()[int(ln)-1].strip(), pair)
print('SEMANTIC INDEX 20 matrix cases, 4 link corrections and 4 optional precision notes')
print('INDEX PASS 162 entries, 18 numbered results, 314 manuscript links to 190 targets')
print('P1 SUBGRAPH PASS all 3010 standalone declarations agree with the integrated scan')
