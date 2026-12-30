"""Audit the request-scoped registrations against the unchanged CR-10 graph."""
import csv
from hashlib import sha256
from pathlib import Path
import sys

from request_surface import NAMES, PREFIX


def check(ok, subject):
    if not ok:
        raise SystemExit('REQUEST GRAPH FAIL ' + str(subject))


def rows(file):
    with Path('Evidence', file + '.tsv').open() as fp:
        return list(csv.DictReader(fp, delimiter='\t'))


def graph(path, footer):
    data = Path(path).read_text().splitlines()
    check(data[-1] == footer, 'inventory footer')
    g, registered = {}, []
    for line in data[:-1]:
        if line.startswith('CHECKED '):
            registered.append(line)
            continue
        tag, owner, kind, n, *refs = line.split('\t')
        check(tag == 'DECL' and kind in ('data', 'thm') and n not in g, n)
        check(all(x[0] in ('t', 'v') for x in refs), n)
        g[n] = (owner, kind, set(refs))
    check(all(x[1:] in g for row in g.values() for x in row[2]), 'open graph')
    return g, registered


def locate(path, keyword, n):
    src, line = path.rsplit(':', 1)
    check(Path(src).read_text().splitlines()[int(line)-1].startswith(
        keyword + ' ' + n.split('.')[-1] + ' '), (n, path))


def reachable(g, n, label=''):
    done, stack = {n}, [n]
    while stack:
        for x in g[stack.pop()][2]:
            if x.startswith(label) and x[1:] not in done:
                done.add(x[1:])
                stack.append(x[1:])
    return done


def compute(parent, enlarged):
    prior, a = graph(parent, 'ADDITION PASS 2045 distinct declarations in 97 modules, 165 in the new proofs')
    g, b = graph(enlarged, 'ADDITION PASS 2090 distinct declarations in 102 modules, 165 in the new proofs')
    check(len(prior) == 2045 and len(g) == 2090 and prior.items() <= g.items(), 'parent graph')
    check(len(a) == 12 and a == b, 'S1–S12')
    P = 'CredProofs.'
    I, F = 'Model.Installation.', 'Model.Family.'
    C, A = 'Theory.Composition.', 'Theory.Append.'
    J = 'Lemmas.Probability.Independent.'
    K = 'Primitives.Challenge.Knowledge'
    H = 'Primitives.Commitment.PublicHiding'
    B = 'Primitives.Commitment.Binding'
    earlier = {'Model.Early.forward', 'Model.Early.forge'}
    adversarial = {K, B} | earlier
    reliability = {I+'Reliable', I+'coreComplete', I+'familyComplete'}
    privacy = {H, I+'corePrivate', I+'familyPrivate', I+'Accurate'}
    tests = rows('RequestTests')
    claims = rows('Requests')
    check(len(claims) == 7 and len(tests) == 7, 'registration counts')
    result = ['id\troot\tfull_count\tstatement_references\tproof_references\texcluded_full_closure\tclosure_sha256']

    def record(row, signature, body, exclude):
        n = row['theorem']
        locate(row.get('proof_source',row.get('source')), 'theorem', n)
        check(n not in prior and g[n][1] == 'thm', n)
        root = row.get('registry',n)
        full = reachable(g,root)
        def names(s):
            return {P+x for x in s}
        for key, items in [('t',signature), ('v',body)]:
            required = names(items)
            direct = {x[1:] for x in g[n][2] if x.startswith(key)}
            check(required <= direct, (row['id'],key,required-direct))
            if key == 't' and 'statement' in row:
                prop = {x[1:] for x in g[row['statement']][2] if x.startswith('v')}
                check(required <= prop, (row['id'],'statement',required-prop))
        blocked = names(exclude)
        check(blocked <= g.keys(), ('unknown control',blocked-g.keys()))
        check(not full & blocked, (row['id'],'excluded',full & blocked))
        summary = sha256(('\n'.join(sorted(full))+'\n').encode()).hexdigest()
        result.append('\t'.join([row['id'],root,str(len(full)),
            *(' '.join(sorted(names(x))) or '-' for x in (signature, body, exclude)), summary]))

    projection = {F+'WellFormed', F+'localRelation', F+'project'}
    extra = {F+'WellFormed', F+'localRelation', 'Model.Attachment.question'}
    wired = {A+'Honest.appendHonestCorrespondence',
             C+'Attachment.attachment_preserves_retained_laws','Theory.Review.restrictWired'}
    positive = [
        ({I+'eligible', I+'aligned', I+'familyComplete'},
         {C+'Openings.local_relations_of_eligible', C+'Completeness.requirements_of_pointwise'}),
        (projection | {I+'familyComplete'}, {J+'unzipped',J+'prob_exists_bad_le_sum'}),
        (projection, {J+'unzipped',J+'distance_independent_le_sum'}),
        ({I+'aligned',I+'familyPrivate',H,I+'Accurate'},
         {C+'Privacy.setup_correct', C+'Privacy.independent_view_factorization',
          C+'Privacy.dummy_on_actual_vector', C+'Openings.local_relations_of_eligible'}),
        (projection | {I+'aligned', H, I+'Accurate'},
         {'Theory.Review.suiteOnRequests','Theory.Review.directSuiteOnRequests'}),
        (extra | {I+'Reliable'}, wired | {C+'Attachment.failure_le_old_add_survival_mul_extra'}),
        (extra | {I+'Accurate'}, wired | {C+'Attachment.exists_admissible_simulator_for_extension'})]
    baseline = {r['statement'].removeprefix('CredProofs.Paper.') for r in rows('Proofs')}
    for i,(name,r,(sig,body)) in enumerate(zip(NAMES,claims,positive),1):
        p, t, reg = r['statement'], r['theorem'], r['registry']
        check((r['id'],p,t,reg)==('Q'+str(i),P+'Paper.Requests.'+name,
              PREFIX+name,P+'Proved.Requests.'+name), name)
        check(g[reg][2] == {'t'+p,'v'+t}, reg)
        locate(r['statement_source'],'def',p)
        locate(r['registration'],'theorem',reg)
        if i <= 5:
            check(r['prior_result'] in baseline, name)
        else:
            tag, lemma = r['prior_result'].split()
            check(tag == 'S3' and prior[P+A+lemma][1]=='thm',name)
        block = adversarial | {I+'coreComplete', I+'corePrivate'}
        block |= privacy if i in (1,2,6) else reliability
        if i in (3,6,7):
            block |= {H, I+'familyPrivate'}
        record(r, sig, body, block)
    R = 'CR10Review.'
    for i,(r,n) in enumerate(zip(tests,[
            'ReviewDomain.on_supported','ReviewDomain.supported_case_exists',
            'ReviewDomain.off_domain', R+'earlierAccepts', R+'earlierRejects',
            R+'unrestrictedSeparation', R+'loggedWithPriorBound']),1):
        check((r['id'],r['theorem']) == ('T'+str(i),P+n),n)
        body = {4:{A+'Projection.appendAcceptanceProjection',A+'Finite.survive'},
                5:{A+'Finite.decode'},6:{A+'Separation.appendSeparation'},
                7:{A+'Logged.appendIssuedRecovery'}}.get(i,set())
        record(r, set(), body, earlier)
    return ('\n'.join(result)+'\n').encode()


if __name__ == '__main__':
    check(len(sys.argv)==3, 'expected old and combined inventory paths')
    data = compute(*sys.argv[1:])
    check(Path('Evidence/RequestDependencies.tsv').read_bytes() == data, 'checked table')
    print('REQUEST GRAPH PASS 2045 original records, 45 additions, 7 corollaries and 7 checks')
    print('REPORT PASS', sha256(data).hexdigest())
