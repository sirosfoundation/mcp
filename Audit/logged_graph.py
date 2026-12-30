"""Preserve the accepted graph and verify the four attribution dependency paths."""
from hashlib import sha256
from pathlib import Path
import sys

from logged_surface import NAMES, PREFIX, ROOT, MODELS, PORT
from request_graph import graph, reachable, rows

BASE = 'ADDITION PASS 2090 distinct declarations in 102 modules, 165 in the new proofs'
EXTENDED = 'ADDITION PASS 2146 distinct declarations in 108 modules, 165 in the new proofs'
P = 'CredProofs.'
E = 'Model.Early.'
A = 'Model.Addition.'
I = 'Theory.Composition.Issuance.'
X = 'LogReview.Example.'
V = 'LogReview.UniqueVector'
B = 'Primitives.Commitment.Binding'
T7 = 'CR10Review.loggedWithPriorBound'
S11 = 'Theory.Append.Logged.'
ROOT_RESULT = 'CredProofs.Results.LoggedRecovery'
FORGERS = {E+'forward', E+'forge'}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def qualified(items):
    return {P+x for x in items}


def record(g, row, i, name):
    key, p, n, reg = (row[k] for k in ('id', 'statement', 'theorem', 'registry'))
    short = name.split('.')[-1]
    check((key, p, n, reg) == ('L'+str(i), P+'Paper.Logged.'+short,
          PREFIX+name, P+'Proved.Logged.'+short), 'name or order')
    for item, token, src, owner in [
        (p, 'def', 'statement_source', ROOT), (n, 'theorem', 'proof_source', PORT[int(i==4)]),
        (reg, 'theorem', 'registration', ROOT_RESULT)]:
        check(g[item][0] == owner and g[item][1] == ('data' if item == p else 'thm'), item)
        check(row[src].split(':')[0] == owner.replace('.', '/') + '.lean', src)
        file, line = row[src].split(':')
        head = Path(file).read_text().splitlines()[int(line)-1].split()
        check(head[:2] == [token, item.split('.')[-1]], row[src])
    check(g[reg][2] == {'t'+p, 'v'+n}, 'registration')
    shared = {E+'miss', E+'unsupported', E+'marginal', E+'writer', E+'publicVectors',
              'Model.Installation.openedTrial', 'Primitives.Challenge.miss'}
    if i == 1:
        sig = shared | {X+'w', X+'tape', B, E+'accepted'}
        proof = {X+x for x in ('pub', 'binding', 'accepts', 'opened', 'supported', 'every_reader')}
        path = {X+x for x in ('score_law', 'one_fails', 'projected_law', 'valid')}
        excluded = {V}
    elif i == 2:
        sig = shared | {V}
        proof = {I+x for x in ('public_law', 'retained_law', 'unsupported_le_miss',
                               'explains_iff_exists_recovered')}
        path = {E+'run', E+'recovered'}
        excluded = {B, 'LogReview.unique_of_full_coverage'}
    elif i == 3:
        sig = {V, 'Primitives.Commitment.commit', 'Model.Family.Request.positions',
               'Model.Family.Request.disclosed', E+'accepted', E+'writer'}
        proof = set()
        path = {'Model.Installation.opens'}
        excluded = {B, E+'publicVectors', E+'miss'}
    else:
        sig = shared | {V, B, 'Primitives.Challenge.Knowledge', A+'issueClosed',
                        A+'projectWallet', A+'issued'}
        proof = {'LogReview.logged_bounds', T7}
        path = {S11+x for x in ('appendIssuedRecovery', 'earlier_law', 'original_law', 'miss_le')}
        path |= {I+'retained_law', E+'recovered', A+'liftOld', A+'carry'}
        excluded = {'LogReview.unique_of_full_coverage'}
    excluded |= FORGERS
    typed = {r[1:] for r in g[n][2] if r[0] == 't'}
    prop = {r[1:] for r in g[p][2] if r[0] == 'v'}
    used = {r[1:] for r in g[n][2] if r[0] == 'v' and g[r[1:]][1] == 'thm'}
    all_refs = reachable(g, reg)
    check(qualified(sig) <= typed and typed <= prop, key+' signature')
    check(qualified(proof) == used, key+' proof')
    check(qualified(path) <= all_refs, key+' path')
    check(qualified(excluded) <= g.keys() and not qualified(excluded) & all_refs, key+' excluded')
    digest = sha256(('\n'.join(sorted(all_refs))+'\n').encode()).hexdigest()
    return '\t'.join([key, reg, str(len(all_refs)),
        *(' '.join(sorted(qualified(x))) or '-' for x in (sig, proof, path, excluded)), digest])


def audit(g):
    claims = rows('Logged')
    check(len(claims) == len(NAMES) == 4, 'four rows')
    out = ['id\troot\tfull_count\tsignature_checks\tdirect_theorems\trequired_path\texcluded\tclosure_sha256']
    for i, (row, name) in enumerate(zip(claims, NAMES), 1):
        out.append(record(g, row, i, name))
    return ('\n'.join(out)+'\n').encode()


def controls(g):
    for name, old, extra, reason in [
        ('logged_bounds', 't'+V, None, 'L2 signature'),
        ('loggedViaUniqueVector', 't'+A+'issueClosed', None, 'L4 signature'),
        ('loggedViaUniqueVector', 'v'+T7, None, 'L4 proof'),
        ('loggedViaUniqueVector', None, 'v'+E+'forge', 'L4 excluded')]:
        n = PREFIX + name
        m, k, refs = g[n]
        altered = set(refs)
        if old:
            altered.remove(old[0]+P+old[1:])
        if extra:
            altered.add(extra[0]+P+extra[1:])
        try:
            audit({**g, n: (m, k, altered)})
        except ValueError as err:
            check(str(err) == reason, (reason, err))
        else:
            raise ValueError('control escaped ' + reason)


def compute(before, after):
    prior, a = graph(before, BASE)
    g, b = graph(after, EXTENDED)
    check(len(prior) == 2090 and len(g) == 2146 and prior.items() <= g.items(), 'parent records')
    check(len(a) == 12 and a == b, 'S1–S12')
    check({g[n][0] for n in g.keys()-prior.keys()} == {*MODELS, ROOT, *PORT, ROOT_RESULT}, 'owners')
    result = audit(g)
    controls(g)
    return result


if __name__ == '__main__':
    check(len(sys.argv) == 3, 'expected request and integrated inventories')
    data = compute(*sys.argv[1:])
    check(Path('Evidence/LoggedDependencies.tsv').read_bytes() == data, 'dependency report')
    print('LOGGED GRAPH PASS 2090 retained, 56 additional declarations, 4 paths and 4 controls')
    print('REPORT PASS', sha256(data).hexdigest())
