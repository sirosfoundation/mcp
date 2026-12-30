"""Cross-check CR-10 statement, proof, registration and test locations for citation."""
from pathlib import Path
import sys

from request_graph import rows


def link(location, name, kind):
    path, line = location.rsplit(':', 1)
    src = Path(path)
    if src.suffix != '.lean' or src.parts[0] != 'CredProofs' or int(line) < 1:
        raise ValueError(location)
    words = src.read_text().splitlines()[int(line)-1].split()
    if words[:2] != [kind, name.split('.')[-1]]:
        raise ValueError((location, name))
    return path + '#L' + line


def links():
    result = ['id\trole\tstatement\tstatement_link\ttheorem\tproof_link\tregistry\tregistration_link']
    for src, prefix, count, role in [
            ('Addition','S',12,'addition'), ('Requests','Q',7,'request'),
            ('RequestTests','T',7,'regression'), ('Logged','L',4,'attribution')]:
        table = rows(src)
        if [r['id'] for r in table] != [prefix + str(i+1) for i in range(count)]:
            raise ValueError(src)
        for r in table:
            n, p, a = r['theorem'], r.get('statement', '-'), r.get('registry', '-')
            proof = link(r.get('proof_source', r.get('source')), n, 'theorem')
            prop = '-' if prefix == 'T' else link(r['statement_source'], p, 'def')
            reg = '-' if prefix in ('T','S') else link(r['registration'], a, 'theorem')
            result.append('\t'.join([r['id'], role, p, prop, n, proof, a, reg]))
    return ('\n'.join(result) + '\n').encode()


if __name__ == '__main__':
    if len(sys.argv) != 1 or links() != Path('Evidence/CR10Links.tsv').read_bytes():
        raise SystemExit('CR-10 LINK FAIL')
    print('CR-10 LINKS PASS 23 propositions, 30 implementations including 7 tests, 11 aliases')
