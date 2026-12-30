"""Check the supplementary statement closure against a separate sealed manifest."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

from freeze import DIGEST, require, compare

ROOT = 'CredProofs.Paper.Generic.Addition'
MODULES = {ROOT, *('CredProofs.Model.Addition' + x for x in ('', 'Recovery', 'Wallet', 'Example'))}
SEAL = Path("Evidence/Statements-CR10.sha256")
EXPECTED = 'dfea81e7a1a92bc63373ca3ca4089df790c534e53e54531b72de3a63a68d6ed0'
sha = lambda v: hashlib.sha256(v).hexdigest()


def compute_addition():
    base = Path("Evidence/Statements-CR9-release.sha256").read_bytes()
    require(sha(base) == DIGEST, "CR-9 digest")
    legacy = {row for row in base.splitlines() if row.startswith((b"file\t", b"decl\t"))}
    pre = Path('Audit/Freeze.lean').read_text()
    require(pre.startswith('import CredProofs.Statements\n'), 'wrong dump driver')
    source = (f'import {ROOT}\n' + pre).encode()
    dump = subprocess.run(['lean', '-j4', '-DwarningAsError=true', '--stdin'],
                          input=source, stdout=subprocess.PIPE, check=True).stdout
    require(dump.endswith(b'\n'), 'truncated inventory')
    names, modules, old, more = set(), set(), set(), set()
    for line in dump.split(b'\n')[:-1]:
        fields = line.split(b'\t')
        if fields[0] == b'MODULE':
            require(len(fields) == 2, 'module')
            m = fields[1].decode()
            require(m not in modules and re.fullmatch(r'CredProofs(\.[A-Za-z0-9_]+)+', m), m)
            modules.add(m)
        else:
            require(fields[0] == b'DECL' and len(fields) == 5, 'unexpected dump line')
            _, mod, n, typ, val = fields
            m = mod.decode()
            require(m in modules and n and typ and val and n not in names, n)
            names.add(n)
            dest = more if m in MODULES else old
            dest.add(b'\t'.join([b'decl', mod, n, sha(typ).encode(), sha(val).encode()]))
    require(MODULES <= modules and len(modules) == 87 + len(MODULES), 'unexpected module set')
    for f in [m.replace('.', '/') + '.lean' for m in sorted(modules)] + [
            'lake-manifest.json', 'lean-toolchain', 'lakefile.toml']:
        dest = more if f.removesuffix('.lean').replace('/', '.') in MODULES else old
        dest.add(f'file\t{f}\t{sha(Path(f).read_bytes())}'.encode())
    compare(b'\n'.join(sorted(legacy)), b'\n'.join(sorted(old)))
    return b'# Addition with the CR-9 import root\n' + b'\n'.join(sorted(more)) + b'\n'


if __name__ == '__main__':
    require(len(sys.argv) == 1, 'verification takes no arguments')
    lock = SEAL.read_bytes()
    require(sha(lock) == EXPECTED, 'CR-10 digest')
    compare(lock, compute_addition())
    print('ADDITION SEALED', len(MODULES), 'sources and', lock.count(b'decl\t'),
          'kernel declarations, all CR-9 pairs retained')
