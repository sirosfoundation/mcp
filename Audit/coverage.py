"""Compare the audit root with the exact source inventory and per-name axiom sets."""
from pathlib import Path
import csv
from collections import Counter

def check(ok, message):
    if not ok:
        raise ValueError(message)

out = Path('.lake/review')
inventory = {str(f.with_suffix('')).replace('/', '.') for t in ('CredProofs','Audit')
             for f in Path(t).rglob('*.lean')} | {'CredProofs'}
check(len(inventory) == 487, 'module total including audit driver')
report = (out/'Release.tsv').read_text().splitlines()
modules = [s.split('\t')[1] for s in report if s.startswith('MODULE\t')]
check(len(modules) == len(set(modules)) == 486 and
      set(modules) == inventory - {'Audit.Release'}, 'full import coverage')
check(len(report) == 487 and report[-1] == 'TOTAL\t486\t8288\t3275\t53480', 'audit totals')
keys = {x['name']:x['kind'] for x in csv.DictReader(open('Evidence/ScopeDeclarations.tsv'), delimiter='\t')}
facts = sorted(s + ('-' if s.endswith('\t') else '') for s in (out/'Axioms.tsv').read_text().splitlines())
check(facts == Path('Evidence/AxiomSets.tsv').read_text().splitlines()[1:], 'per-name axiom drift')
names = set()
types = Counter()
for row in facts:
    origin, kind, name, axioms = row.split('\t')
    check(name not in names, name)
    names.add(name)
    types[origin,kind] += 1
    check((origin == 'library' and keys.get(name) == kind) or
          (origin == 'audit' and name not in keys), 'origin ' + name)
    check(axioms == '-' or set(axioms.split()) <= {'Classical.choice','propext','Quot.sound'}, 'axiom ' + name)
check(types == {('library','thm'):3153,('library','data'):4854,
                ('audit','thm'):122,('audit','data'):159}, 'constant kinds')
check(keys.keys() <= names, 'incomplete coverage')
print('TRUST PASS 8007 library + 281 audit-only declarations, 53480 reachable including dependencies')
print('COVERAGE PASS 454 library + 33 audit modules including declaration-free audit driver')
