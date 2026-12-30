"""Independently pin the request propositions and reviewed source theorem types."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from freeze import compare, require, MANIFEST, DIGEST
from addition_surface import SEAL, EXPECTED

ROOT = 'CredProofs.Paper.Generic.RequestScope'
IMPL = 'CredProofs.Theory.Requests.CR10Scoped'
PREFIX = 'CredProofs.Theory.Review.'
NAMES = ('stagesOnRequests', 'membersCompleteOnRequests', 'suiteOnRequests',
         'directSuiteOnRequests', 'directOnRequests', 'reliableOnRequests',
         'accurateOnRequests')
LOCK = Path('Evidence/Statements-Requests.sha256')
PIN = '51b8a8a2a7ac3c3bc8de7db296f79c29f47b53dab8ac9d2d390d4aa315413284'
sha = lambda b: sha256(b).hexdigest()


def dump(root):
    driver = Path('Audit/Freeze.lean').read_text()
    require(driver.startswith('import CredProofs.Statements\n'), 'freeze driver')
    source = driver.replace('import CredProofs.Statements\n', 'import ' + root + '\n', 1)
    if root != ROOT:
        # Select just the module whose headers were independently reviewed.
        match = 'if m.toString.startsWith "CredProofs." then'
        require(driver.count(match) == 1, 'module selector')
        source = source.replace(match, 'if m.toString == "' + root + '" then')
    result = subprocess.run(['lean', '-j3', '-DwarningAsError=true', '--stdin'],
                            input=source.encode(), stdout=subprocess.PIPE, check=True)
    mods, decls = set(), {}
    for line in result.stdout.splitlines():
        fields = line.decode().split('\t')
        if len(fields) == 2 and fields[0] == 'MODULE':
            require(fields[1] not in mods, 'repeated module')
            mods.add(fields[1])
            continue
        require(len(fields) == 5 and fields[0] == 'DECL', 'dump row')
        _, m, n, ty, val = fields
        require(n not in decls and m in mods, 'repeated or unowned declaration')
        decls[n] = (m, sha(ty.encode()), sha(val.encode()))
    require(root in mods, 'missing module ' + root)
    return mods, decls


def compute(implementation):
    legacy = set()
    for path, digest in [(MANIFEST, DIGEST), (SEAL, EXPECTED)]:
        data = path.read_bytes()
        require(sha(data) == digest, 'parent manifest')
        legacy.update(data.decode().splitlines())
    mods, declarations = dump(ROOT)
    new = []
    for m in sorted(mods):
        src = m.replace('.', '/') + '.lean'
        line = '\t'.join(('file', src, sha(Path(src).read_bytes())))
        if m == ROOT:
            new.append(line)
        else:
            require(line in legacy, 'outside statement import ' + m)
    for n, (m, ty, val) in sorted(declarations.items()):
        line = '\t'.join(('decl', m, n, ty, val))
        if m == ROOT:
            new.append(line)
        else:
            require(line in legacy, 'changed parent declaration ' + n)
    _, reviewed = dump(implementation)
    for name in NAMES:
        require(declarations['CredProofs.Paper.Requests.' + name][0] == ROOT, name)
        m, ty, _ = reviewed[PREFIX + name]
        require(m == implementation, 'wrong theorem owner')
        new.append('\t'.join(('type', PREFIX + name, ty)))
    return ('# Request statements and exact reviewed theorem types\n' +
            '\n'.join(new) + '\n').encode()


if __name__ == '__main__':
    require(len(sys.argv) == 1, 'verification takes no arguments')
    lock = LOCK.read_bytes()
    require(sha(lock) == PIN, 'request seal')
    compare(lock, compute(IMPL))
    print('REQUEST SEAL PASS', len(NAMES), 'reviewed theorem types and full statement module')
