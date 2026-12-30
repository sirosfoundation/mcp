"""One-time provenance comparison. Requires the reviewed inputs compiled in isolation."""
import json
import subprocess
import sys
from pathlib import Path

from logged_surface import MODELS, MODEL_NAMES, NAMES, ORIGINAL, PORT, PREFIX, sha, require


def read(module):
    src = Path('Audit/Freeze.lean').read_text()
    src = src.replace('import CredProofs.Statements\n', 'import ' + module + '\n', 1)
    src = src.replace('if m.toString.startsWith "CredProofs." then',
                      'if m.toString == "' + module + '" then')
    out = subprocess.run(['lean', '-j3', '-DwarningAsError=true', '--stdin'],
                         input=src, text=True, stdout=subprocess.PIPE, check=True)
    records = {}
    for line in out.stdout.splitlines():
        bits = line.split('\t')
        if bits == ['MODULE', module]:
            continue
        tag, m, n, ty, val = bits
        require(tag == 'DECL' and m == module and n not in records, 'unexpected owner')
        records[n] = (ty, val)
    return records


def name(parts):
    n = ['anonymous']
    for p in parts:
        n = ['str', n, p]
    return n


def differences(a, b, target):
    """Count only a change of module tag in an anonymous lambda's generated name."""
    if a == b:
        return 0
    require(isinstance(a, list) and isinstance(b, list) and len(a) == len(b)
            and a and a[0] == b[0], 'unexpected expression change')
    if a[0] == 'lam' and a[1] != b[1]:
        left, right = a[1], b[1]
        for kind in ['num', 'str', 'str', 'num']:
            require(left[0] == right[0] == kind and left[2] == right[2], 'binder scope')
            left, right = left[1], right[1]
        require(left == name(['x', '_@', ORIGINAL[0]]) and
                right == name(['x', '_@', *target.split('.')]), 'unexpected binder')
        return 1 + sum(differences(x, y, target) for x, y in zip(a[2:], b[2:]))
    return sum(differences(x, y, target) for x, y in zip(a[1:], b[1:]))


def report():
    staged = Path('../review/relocation')
    for src, dest in [(ORIGINAL[0], MODELS[1]), *zip(ORIGINAL, PORT)]:
        path = staged / (dest.replace('.', '/') + '.lean')
        require(path.read_bytes() == Path('../review', src + '.lean').read_bytes(), dest)
    old = read(ORIGINAL[0]) | read(ORIGINAL[1])
    new = {m: read(m) for m in (MODELS[1], *PORT)}
    lines = ['name\tfield\toriginal_sha256\tstaged_sha256\tlambda_module_tags']
    for key in (*MODEL_NAMES, *NAMES):
        n = PREFIX + key
        dest = MODELS[1] if key in MODEL_NAMES else PORT[int(key == NAMES[-1])]
        for j, kind in enumerate(('type', 'value') if key in MODEL_NAMES else ('type',)):
            x, y = old[n][j], new[dest][n][j]
            count = differences(json.loads(x), json.loads(y), dest)
            require((x == y) == (count == 0), 'unclassified change ' + n)
            lines.append('\t'.join([n, kind, sha(x.encode()), sha(y.encode()), str(count)]))
    return ('\n'.join(lines) + '\n').encode()


if __name__ == '__main__':
    require(len(sys.argv) == 1, 'no options')
    sys.stdout.buffer.write(report())
