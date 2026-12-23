"""Independent finite data checks for statement review, never a proof input."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

bits = (False, True)
def law(samples):
    xs = list(samples)
    return {x: Q(count, len(xs)) for x, count in Counter(xs).items()}

def tv(p, q):
    return sum(abs(p.get(x, 0) - q.get(x, 0)) for x in set(p) | set(q)) / 2

def check(label, condition):
    if not condition:
        raise SystemExit("FAIL " + label)
    print("FINITE", label)

def run():
    # §VI.D, visible opening and independent refusal.
    check("bit-full", law(bits) == {False: Q(1,2), True: Q(1,2)})
    check("bit-fixed", tv(law([False]),law([True])) == 1)
    extended = law((r,s,True if s else None) for r,s in product(bits,repeat=2))
    check("visible-refusal", len(extended) == 4 and all((r,False,None) in extended for r in bits))
    # §VI.D, public setup randomized separately from the opening.
    def flag(b):
        return law((u,b^r,b) for u,r in product(bits,repeat=2))
    sim = law((u,r,True) for u,r in product(bits,repeat=2))
    check("old-flag", tv(flag(True),sim) == 0)
    check("new-flag", tv(flag(False),flag(True)) == 1)
    def label(hidden, choose):
        return law((u,hidden and choose(u)==u) for u in bits)
    check("fixed-label", tv(label(True,lambda _: True),label(False,lambda _: True)) == Q(1,2))
    check("selected-label", tv(label(True,lambda u:u),label(False,lambda u:u)) == 1)
    # §V.A, a shared answer is read on a retry.
    def attempt(draw, cache):
        q = cache.setdefault(None,draw[0])
        return cache.setdefault(q,draw[1])
    def pair(draw):
        cache = {}
        x = attempt(draw[:2],cache)
        y = attempt(draw[2:],cache)
        return x,y,len(cache)
    retries = law(pair(draw) for draw in product(bits,repeat=4))
    check("stopped-cache", retries == {(False,False,2):Q(1,2),(True,True,2):Q(1,2)})
    # §VI.A–C, exact boundary values for the conditional failure expression.
    rates=[Q(i,4) for i in range(5)]
    for f,c in product(rates,repeat=2):
        check_value = f+(1-f)*c
        if not (f <= check_value <= 1 and check_value == 1-(1-f)*(1-c)):
            raise SystemExit("failure arithmetic mismatch")
    check("failure-grid",len(rates)**2==25)
    # Candidate Appendix B. Verify the arithmetic separately from guard eligibility.
    r = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    wide = 2**384
    check("wide-challenge", Q((wide+r-1)//r,wide) <= Q(2,r))
    for pm in (0,1):
        n = 2+pm
        # Two unused preparation allowances when randomizers are sampled as units.
        slots = 2 + 2 + n + (8+n) + pm
        check("bbs-"+str(pm), slots == 16+3*pm and Q(slots+2,r) <= Q(1,2**250))
        check("ps-"+str(pm), (1-Q(1,r))**pm == 1-Q(pm,r))
        check("keyed-"+str(pm), n+2+pm == (4,6)[pm] and 0 < (1-Q(1,r))**(n+2+pm))
    check("ps-issuer-convention", 0 < 1-(1-Q(1,r))**7 <= Q(7,r))
    check("auxiliary-atom", Q(2,3) + Q(1,3) == 1)
    # All supported offsets for the illustrated DATE interval.
    width = 40176
    n = width.bit_length()-1
    last = width-2**n+1
    for v in range(width+1):
        flag = int(v>=2**n)
        rem = v - flag*last
        if not (0 <= rem < 2**n and
            sum(((rem>>i)&1)*2**i for i in range(n)) + last*flag == v):
            raise SystemExit("DATE digit reconstruction")
    check("date-interval", last == 7409 and n == 15)
    for i in range(1,7):
        field=range(7)
        # Affine group over seven elements as a finite sampling check only.
        vectors=[]
        for u in field:
            def numerator(d):
                return (2+i*d+3*u)%7
            d=int(numerator(0)==0)
            if numerator(d)==0:
                raise SystemExit("auxiliary vector not admitted")
            vectors.append((d,1,1,u,0,0))
        check("private-sample-"+str(i), max(law(vectors).values()) == Q(1,7)
              and all(len({0,(-x)%7})==2 for x in field if x))

if __name__=="__main__":
    run()
