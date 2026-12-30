"""Verify the supplement and the review table from Audit/Addition.lean.

Run with the path to its raw stdout. No dependency is inferred from mere
co-import. A reference can occur in an expression's type and in its value.
"""
import csv
import hashlib
from pathlib import Path
import re
import sys


def require(test, info):
    if not test:
        raise SystemExit('ADDITION FAIL ' + str(info))


def rows(name):
    with (Path('Evidence') / (name + '.tsv')).open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def location(loc, head):
    p, ln = loc.split(':')
    text = Path(p).read_text().splitlines()
    require(text[int(ln)-1].startswith(head), (loc, head))


require(len(sys.argv) == 2, 'expected a raw audit dump')
P = 'CredProofs.'
A = P+'Theory.Append.'
C = P+'Theory.Composition.'
M = P+'Model.'
I = M+'Installation.'
E = M+'Early.'
Q = P+'Primitives.'
T = P+'Paper.'
types, values, thm, check = {}, {}, set(), {}
raw = Path(sys.argv[1]).read_text().splitlines()
require(raw[-1] == 'ADDITION PASS 2045 distinct declarations in 97 modules, 165 in the new proofs',
        'missing inventory footer')
for line in raw[:-1]:
    if line.startswith('CHECKED '):
        _, case, st, result, ax = line.split(' ', 4)
        require(case not in check and ax.startswith('#['), case)
        check[case] = (st, result)
        continue
    tag, module, kind, n, *es = line.split('\t')
    require(tag == 'DECL' and module.startswith(P) and n not in types, n)
    require(kind in ('data', 'thm') and all(x[0] in 'tv' for x in es), n)
    if kind == 'thm':
        thm.add(n)
    types[n] = {x[1:] for x in es if x[0] == 't'}
    values[n] = {x[1:] for x in es if x[0] == 'v'}
require(len(types) == 2045 and len(check) == 12, 'counts')
require(all((types[n] | values[n]) <= types.keys() for n in types), 'open graph')


def reachable(n, only_body=False):
    seen, todo = {n}, [n]
    while todo:
        here = todo.pop()
        nexts = values[here] if only_body else values[here] | types[here]
        for x in nexts - seen:
            todo.append(x)
            seen.add(x)
    return seen


all_rows = rows('Addition')
require([r['id'] for r in all_rows] == [f'S{i}' for i in range(1,13)], 'S1 to S12')
proofs = {r['statement'][len(T):]:r['theorem'] for r in rows('Proofs')
          if r['section'] in ('IV', 'VI')}
extra = {}
for r in all_rows:
    sid, st, res = r['id'], r['statement'], r['theorem']
    name = st.split('.')[-1]
    require(check[sid] == (st, res) and res in thm and types[res] == {st}, sid)
    require(st == T+'Append.'+name and res.startswith(A), st)
    location(r['statement_source'], 'def '+name+' : Prop :=')
    location(r['proof_source'], 'theorem '+name+' : Paper.Append.'+name+' :=')
    extra[sid] = res
    proofs['Append.'+name] = res
require(len(set(extra.values())) == 12, 'unique results')

source_names = {}
for path in sorted([*Path('CredProofs/Model').glob('Addition*.lean'),
                    Path('CredProofs/Paper/Generic/Addition.lean'),
                    *Path('CredProofs/Theory/Append').glob('*.lean')]):
    ns = []
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end '):
            require(ns.pop() == line.split()[1], line)
        m = re.match(r'^(?:noncomputable )?(theorem|def|structure|abbrev|lemma) ([^\s:(]+)', line)
        if m:
            n = '.'.join(ns + [m[2]])
            require(n not in source_names and n in types, n)
            require((m[1] in ('theorem','lemma')) == (n in thm), n)
            source_names[n] = (f'{path}:{i}', m[1])
    require(not ns, path)
origins = rows('AdditionOrigins')
require(len(source_names) == len(origins) == 170, 'supplementary source declarations')
for r in origins:
    n = r['declaration']
    require(source_names.pop(n,None) == (r['source'], r['kind']), (n, 'origin'))
    require(r['basis'] and r['meaning'] and r['predecessor_or_comparison'], n)
require(not source_names, 'unmapped source')
print('PROVENANCE PASS 170 first-party declarations with source locations')

# All 20 original cases stay keyed by one operation and one property. Check
# each branch of the exact old implementation as well as references in Lean.
matrix = rows('Matrix')
matrix_name = P+'Theory.Reuse.Matrix.reuse_case'
text = Path('CredProofs/Theory/Reuse/Matrix.lean').read_text()
cases = re.split(r'(?m)^  \| \.(\w+), \.(\w+) =>', text.split('theorem reuse_case :')[1])[1:]
branches = {(op,pr):body for op,pr,body in zip(cases[0::3],cases[1::3],cases[2::3])}
require(len(branches) == 20 == len(matrix), '20 branches')
for r in matrix:
    code = branches[r['operation'],r['property']]
    for s in r['conjuncts'].split():
        name = proofs[s]
        require(name.split('.')[-1] in code and name in values[matrix_name], (s,code))
    if r['operation'] == 'removePredicate' and r['property'] in ('knowledge','issuance'):
        require(r['route'] == 'requalification', r)
supplement = rows("AdditionMatrix")
require(len(supplement) == len(matrix), "addition matrix coverage")
for m, s in zip(matrix, supplement):
    require((m["operation"],m["property"],m["conjuncts"]) ==
            (s["operation"],s["property"],s["baseline_statements"]), "matrix key")
    require(s["baseline_implementations"].split() == [proofs[x] for x in m["conjuncts"].split()],
            "changed matrix evidence")
    require((s["supplement"] != "-") == (m["operation"] == "addPredicate"), "addition scope")
    if s["supplement"] != "-":
        for tag in s["supplement"].split():
            require(extra.get(tag, A+tag) in thm, tag)
print('MATRIX PASS 20 preserved branches with the registered implementations')

B = Q+'Commitment.Binding'
H = Q+'Commitment.PublicHiding'
K = Q+'Challenge.Knowledge'
fresh = {E+'forge', E+'forward', C+'Issuance.miss_le_opening_error_add_forgery',
         C+'Issuance.issue_at', C+'Issuance.forward_preserves_log_and_output_law'}
locals_only = {I+'qualified', I+'coreTrial', M+'Family.game', I+'closes'}
priv = {H, I+'corePrivate', I+'familyPrivate', I+'Accurate'}
complete = {I+'Reliable', I+'coreComplete', I+'familyComplete', M+'Honest.requirements'}
forbidden = {K,B} | fresh
report = ['root\ttype_closure\tbody_only_closure\tfull_closure\trequired_in_signature_or_statement\trequired_by_body\tabsent_from_full_closure\tbody_theorem_names_sha256']


def assess(ref, required=(), body=(), absent=()):
    n = extra.get(ref, proofs.get(ref, ref))
    require(n in thm, n)
    targets = set().union(*(reachable(x) for x in types[n]))
    flow = reachable(n, True) - {n}
    full = reachable(n)
    for check_set, pool, label in [(required,targets,'signature'),(body,flow,'body')]:
        require(set(check_set) <= pool, (label,ref,set(check_set)-pool))
    require(set(absent) <= types.keys(), ('unknown negative control',set(absent)-types.keys()))
    require(not (set(absent) & full), ('excluded reference',ref,set(absent)&full))
    digest = hashlib.sha256(('\n'.join(sorted(flow & thm))+'\n').encode()).hexdigest()
    report.append('\t'.join([n,str(len(targets)),str(len(flow)),str(len(full)),
                  *(' '.join(sorted(s)) or '-' for s in (required,body,absent)),digest]))


assess('Th.complete', [M+'Honest.requirements'], absent=forbidden|priv)
assess('Lem.completeProjection', [I+'coreComplete',I+'familyComplete',I+'eligible'],
       absent=forbidden|priv)
assess('Lem.stages', [M+'Honest.requirements', I+'eligible'], absent=forbidden|priv)
assess('Lem.tapeProjection', [I+'coreTape',I+'familyTape'], absent=forbidden|priv)
assess('Lem.project', [I+'coreTape',I+'familyTape'], absent=forbidden|priv)
for name in ['Th.knowledge','Th.openings']:
    assess(name, [I+'qualified',I+'closes',K,B],
           [C+'Knowledge.exists_opening_reader_of_local_closure',proofs['Lem.project']],
           fresh|priv|complete)
assess('Lem.forwardLaw',[E+'forward',E+'run'],absent=priv|complete)
assess('Th.issue',[E+'forge',E+'forward',E+'publicVectors',I+'qualified',B,K],
       [proofs['Lem.forwardLaw'],C+'Knowledge.exists_opening_reader_of_local_closure'],priv|complete)
assess('Th.directPrivacy',[H,I+'corePrivate',I+'familyPrivate',I+'independentVisible'],
       absent=forbidden|complete)
assess('Lem.memberDirect',[H,I+'corePrivate'],[proofs['Lem.memberPrivacy'],
       proofs['Th.directPrivacy'],proofs['Lem.visibleProjection']],forbidden|complete)
assess('Transfer.privacy',[M+'Side.covers',I+'Accurate',I+'corePrivate',I+'reconstructs'],
       [proofs['Lem.sandwich']],forbidden|complete|{I+'familyPrivate',H})
assess('Ex.visibleFailure',[T+'Prop.bit'],[proofs['Prop.bit']])
assess('Prop.knowledgeSeparation',[K,B],[P+'Theory.Reuse.Separation.miss_one'])
for name in ['Lem.bridgeKnowledge','Lem.bridgeIssue']:
    assess(name,[K,B,I+'coreTrial',M+'Converter.preserves',M+'Converter.realizes'],
           [C+'Bridge.recover'],priv|complete|({M+'Family.game'} if name.endswith('Issue')
             else fresh | {M+'Family.game'}))
assess('S1',body=[A+'Projection.old_first'])
assess('S2',body=[A+'Projection.form'])
assess('S3',body=[A+'Honest.realLaw',A+'Honest.simLaw'],absent=forbidden|priv|complete)
assess('S4',body=[A+'Projection.previous_faithful',A+'Projection.additional_faithful'],
       absent=forbidden|priv|complete|{I+'coreTrial'})
assess('S5',[K,M+'Selection.Blocks.closes'],[extra['S4'],C+'Extension.two_blocks'],
       fresh|priv|complete|{B,I+'coreTrial'})
assess('S6',[K,B,I+'closes'],[extra['S5'],C+'Knowledge.ordinary_at'],fresh|priv|complete)
assess('S7',[K,B,E+'forge',E+'forward',E+'publicVectors'],
       [extra['S5'],C+'Issuance.issue_at',proofs['Lem.forwardLaw']],priv|complete)
assess('S8',[I+'opens',M+'Addition.pairs'],[A+'Assembly.agree_or_report'],forbidden|priv|complete)
assess('S9',[K,B,M+'Addition.closed',I+'openedTrial'],[extra['S1'],extra['S2'],extra['S8']],
       locals_only|priv|complete|fresh)
assess('S10',[E+'run',M+'Addition.projectWallet',M+'Addition.projectedRun'],
       [A+'Wallet.carry_law',A+'Projection.old_first'],forbidden|priv|complete)
assess('S11',[K,B,E+'miss',E+'publicVectors',M+'Addition.issueClosed'],
       [extra['S10'],extra['S8'],extra['S2'],C+'Issuance.unsupported_le_miss'],
       locals_only|priv|complete|fresh|{extra['S7'],extra['S9']})
assess('S12',[K,B,I+'projects'],[extra['S9'],A+'Finite.strict',A+'Finite.survive',
       A+'Separation.retained_one',A+'Separation.projected_one'],fresh|{extra['S5'],extra['S6'],
       proofs['Prop.knowledgeSeparation']})
assess(A+'Consequences.reliable',[I+'Reliable'],[extra['S3'],proofs['EditRule.attachFailure']],
       forbidden|priv)
assess(A+'Consequences.accurate',[I+'Accurate'],[extra['S3'],proofs['EditRule.attachPrivacy']],
       forbidden|complete|{I+'corePrivate',I+'familyPrivate',H})
assess(A+'Regression.actualTransfer',body=[extra['S11'],A+'Regression.withRetry',
       A+'Regression.signingRefusal'],absent=fresh)
for name in 'emptyKnowledge sharedSlot previouslyUnused signingRefusal withRetry zeroCap fresh earlierMiss actualTransfer'.split():
    require(A+'Regression.'+name in thm, name)
print('DEPENDENCIES PASS',len(report)-1,'roots, 9 regression endpoints')
expected = '\n'.join(report)+'\n'
output = Path('.lake/append-dependencies.tsv')
output.parent.mkdir(exist_ok=True)
output.write_text(expected)
require(Path('Evidence/AdditionDependencies.tsv').read_text() == expected, 'dependency report')
print('REPORT PASS',hashlib.sha256(expected.encode()).hexdigest())
