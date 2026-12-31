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
check(len(inventory) == 454, 'module total including audit driver')
report = (out/'Release.tsv').read_text().splitlines()
modules = [s.split('\t')[1] for s in report if s.startswith('MODULE\t')]
check(len(modules) == len(set(modules)) == 453 and
      set(modules) == inventory - {'Audit.Release'}, 'full import coverage')
check(len(report) == 454 and report[-1] == 'TOTAL\t453\t7667\t3022\t52825', 'audit totals')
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
check(types == {('library','thm'):2899,('library','data'):4486,
                ('audit','thm'):123,('audit','data'):159}, 'constant kinds')
check(keys.keys() <= names, 'incomplete coverage')
print('TRUST PASS 7385 library + 282 audit declarations, 52825 reachable including dependencies')
print('COVERAGE PASS 422 library + 32 audit modules including declaration-free audit driver')
