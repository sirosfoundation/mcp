"""Compare the four reviewed headers and the wallet model with the pre-port seal."""
import csv
from pathlib import Path
import sys

from freeze import compare, require, MANIFEST, DIGEST
from addition_surface import SEAL, EXPECTED
from request_surface import LOCK as PRIOR, PIN as OLD, dump, sha

ROOT = 'CredProofs.Paper.Generic.LoggedRecovery'
MODELS = ('CredProofs.Model.Logged', 'CredProofs.Model.LoggedExample')
SURFACE = {*MODELS, ROOT}
PREFIX = 'CredProofs.LogReview.'
NAMES = ('Example.separation', 'logged_bounds', 'unique_of_full_coverage',
         'loggedViaUniqueVector')
ORIGINAL = ('CR10LogCheck', 'CR10AttributionTransfer')
PORT = tuple('CredProofs.Theory.Attribution.' + x for x in ORIGINAL)
MODEL_NAMES = ('UniqueVector', *('Example.' + x for x in
               'c row sameBit auth f s g q w tape'.split()))
LOCK = Path('Evidence/Statements-Logged.sha256')
PIN = '16e61647a0e9470df52c272e6b816ce78941f4e0434955ab3277c2914d7d992a'


RELOCATION = Path('Evidence/LoggedRelocation.tsv')
REFERENCE = '093f37a7aa370c29cbca7c92664cfcb2b23f3fe042d56dd51909d14b82c3d055'


def compute(preport=False):
    for path, digest in [(MANIFEST, DIGEST), (SEAL, EXPECTED), (PRIOR, OLD)]:
        require(sha(path.read_bytes()) == digest, 'parent manifest ' + str(path))
    new = ['# Logged recovery model, propositions and original reviewed theorem types']
    declarations = {}
    for m in (*MODELS, ROOT):
        mods, items = dump(m)
        require(mods == {m} and not declarations.keys() & items.keys(), 'overlap ' + m)
        declarations.update(items)
        src = m.replace('.', '/') + '.lean'
        new.append('\t'.join(('file', src, sha(Path(src).read_bytes()))))
        for n, (owner, ty, val) in sorted(items.items()):
            new.append('\t'.join(('decl', owner, n, ty, val)))
    require(sha(RELOCATION.read_bytes()) == REFERENCE, 'reviewer comparison table')
    with RELOCATION.open() as fp:
        rows = list(csv.DictReader(fp, delimiter='\t'))
    lookup = {(r['name'], r['field']): r['staged_sha256'] for r in rows}
    require(len(lookup) == len(rows) == 2 * len(MODEL_NAMES) + len(NAMES), 'reference set')
    if not preport:
        log, transfer = (dump(m)[1] for m in PORT)
    for name in MODEL_NAMES:
        n = PREFIX + name
        require(declarations[n][0] in MODELS, n)
        require((lookup[n, 'type'], lookup[n, 'value']) == declarations[n][1:],
                'reviewed model ' + n)
    for name in NAMES:
        n = PREFIX + name
        p = 'CredProofs.Paper.Logged.' + name.split('.')[-1]
        require(declarations[p][0] == ROOT, p)
        last = name == NAMES[-1]
        ty = lookup[n, 'type']
        if not preport:
            owner, actual, _ = (transfer if last else log)[n]
            require(owner == PORT[int(last)] and actual == ty, 'reviewed type ' + n)
        new.append('\t'.join(('type', n, ty)))
    return ('\n'.join(new) + '\n').encode()


if __name__ == '__main__':
    require(len(sys.argv) == 1, 'verification takes no arguments')
    lock = LOCK.read_bytes()
    require(sha(lock) == PIN, 'logged statement seal')
    compare(lock, compute())
    print('LOGGED SEAL PASS 4 reviewed types, 11 model definitions and 4 propositions')
