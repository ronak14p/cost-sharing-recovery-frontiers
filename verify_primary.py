"""Independent finite checks. All numerical certificates use exact fractions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

counts = Counter()


def check(category, condition):
    if not condition:
        raise AssertionError(category)
    counts[category] += 1


def players(s):
    return tuple(i for i in range(s.bit_length()) if s >> i & 1)


def subsets(s):
    full = s
    while s:
        yield s
        s = (s - 1) & full


def table(n, f):
    return {s: Q(f(s)) for s in range(1 << n)}


def game(c):
    check("normalization", c[0] == 0)
    for t in c:
        for s in subsets(t):
            check("monotonicity", c[s] <= c[t])


def primal(c, x, b, r=None, cap=100):
    for t in c:
        total = sum(x(t, i) for i in players(t))
        check("budgets", b*c[t] <= total <= c[t])
        for i in players(t):
            check("nonnegative", x(t, i) >= 0)
        if r is not None and t.bit_count() <= cap:
            for s in subsets(t):
                for i in players(s):
                    check("inclusions", x(t, i) <= r*x(s, i))


def dual(c, b, r, z, y, w):
    """Verify every coefficient independently, including unused columns."""
    if any(v < 0 for row in (z, y, w) for v in row.values()):
        return False
    if not set(z) | set(y) <= c.keys():
        return False
    d = {(s, i): y.get(s, 0)-z.get(s, 0) for s in c for i in players(s)}
    for (s, t, i), v in w.items():
        if s & t != s or s == t or (s, i) not in d or t not in c:
            return False
        d[t, i] += v
        d[s, i] -= r*v
    den = sum(z[s]*c[s] for s in z)
    return den > 0 and min(d.values()) >= 0 and sum(y[s]*c[s] for s in y) == b*den


def certify(c, b, r, z, y, w):
    if b == 1:
        t = max(c)
        z, y, w = {t: 1}, {t: 1}, {}
    check("tight duals", dual(c, b, r, z, y, w))
    check("negative controls", not dual(c, b+Q(1, 1000), r, z, y, w))
    if w:
        bad = dict(w)
        del bad[next(iter(w))]
        check("negative controls", not dual(c, b, r, z, y, bad))


def singletons(c, t, b, r):
    certify(c, b, r, {t: 1}, {1 << i: r for i in players(t)},
            {(1 << i, t, i): 1 for i in players(t)})


def order_price(order, intercept, d):
    rank = {i: k for k, i in enumerate(order)}
    return lambda s, i: intercept[i]+sum(d[i, j] for j in players(s) if rank[j] < rank[i])


def incentive(x, order=None):
    bids = tuple(product(map(Q, (0, 1, 2)), repeat=3))
    def outcome(v):
        if order is None:
            s = 7
            while True:
                t = sum(1 << i for i in players(s) if v[i] >= x(s, i))
                if t == s:
                    return t
                s = t
        s = 0
        for i in order:
            if v[i] >= x(s, i):
                s |= 1 << i
        return s
    out = {v: outcome(v) for v in bids}
    for v, w in product(bids, repeat=2):
        def u(s, i):
            return v[i]-x(s, i) if s >> i & 1 else Q(0)
        diff = [u(out[w], i)-u(out[v], i) for i in range(3)]
        for C in range(1, 8):
            if all(v[i] == w[i] for i in players(7 ^ C)):
                g = [diff[i] for i in players(C)]
                if order is None:
                    check("strong deviations", min(g) < 0 or max(g) <= 0)
                else:
                    check("weak deviations", min(g) <= 0)


R = [Q(1), Q(7, 6), Q(4, 3), Q(3, 2), Q(2), Q(3)]
for p in [Q(2), Q(9, 4), Q(5, 2), Q(11, 4), Q(3)]:
    c = table(3, lambda s: p if s == 3 else s.bit_count())
    game(c)
    check("core", c[7] == 3 and all(s.bit_count() <= c[s] for s in c))
    for r in R+[p/2]:
        b = min(Q(1), 2*r/p)
        x = lambda s, i: min(r, p/2) if s == 3 else Q(1)
        primal(c, x, b, r)
        singletons(c, 3, b, r)
        for affine in (False, True):
            t = min(p*6/(p+4) if affine else p, 1+r)
            def price(s, i):
                if i == 0:
                    return Q(1)
                if i == 1:
                    return t-1 if s & 1 else Q(1)
                if affine:
                    return 1+(s & 3).bit_count()*(2-t)/2
                return 3-t if s & 3 == 3 else Q(1)
            primal(c, price, t/p, r)
            for s in c:
                for i in players(s):
                    check("offer consistency", price(s, i) == price(s & ((1 << i)-1), i))
            check("sequential ceilings", t/p == min(6/(p+4) if affine else Q(1), (1+r)/p))
        if r == 1 and p == 3:
            incentive(x)
    b = 6/(p+4)
    for order in permutations(range(3)):
        d = {(i, j): b*c[(1 << i) | (1 << j)]-2 for i, j in permutations(range(3), 2)}
        x = order_price(order, (Q(1),)*3, d)
        primal(c, x, b)
        # Pair sum minus all singleton sums minus grand total vanishes
        # column by column, even with arbitrary signed adjustments.
        for u in range(3):
            for v in range(3):
                def column(s):
                    return int(u in players(s) and (v == u or
                               (v in players(s) and order.index(v) < order.index(u))))
                check("affine columns", sum(column(s) for s in (3, 5, 6)) ==
                      sum(column(s) for s in (1, 2, 4, 7)))
        check("affine duals", b*sum(c[s] for s in (3, 5, 6)) == sum(c[s] for s in (1, 2, 4, 7)))
        if p == 3:
            incentive(x, order)
            check("negative controls", any(x(3, i) > x(1 << i, i) for i in (0, 1)))

for n in range(2, 8):
    for k in range(2, n+1):
        c = table(n, lambda s: s.bit_count()*(1 if s.bit_count() < k else 2))
        game(c)
        for m in range(1, n+1):
            for r in R:
                b = min(Q(1), r/2) if k <= m else Q(1)
                x = lambda s, i: Q(1) if s.bit_count() < k else (
                    min(r, Q(2)) if s.bit_count() <= m else Q(2))
                primal(c, x, b, r, m)
                singletons(c, (1 << k)-1, b, r)

edges = [3, 6, 12, 9]
def cover(f):
    s = 0
    for j in players(f):
        s |= edges[j]
    return s


def connected(f):
    s = 1
    for _ in range(4):
        for j in players(f):
            if s & edges[j]:
                s |= edges[j]
    return s


def network(service):
    return table(4, lambda s: min(f.bit_count() for f in range(16) if service(f) & s == s))


c = network(cover)
game(c)
triples = [7, 11, 13, 14]
for r in R:
    b = min(Q(1), 3*r/4)
    def rate(s, i):
        return min(r/2, Q(2, 3)) if s in triples else Q(1, 2) if s in edges+[15] else Q(1)
    primal(c, rate, b, r)
    w = {}
    for t in triples:
        for i in players(t):
            choices = [e for e in edges if e & t == e and i in players(e)]
            for e in choices:
                w[e, t, i] = Q(1, len(choices))
    certify(c, b, r, dict.fromkeys(triples, 1), dict.fromkeys(edges, 3*r/2), w)

c = network(connected)
game(c)
def root(s, i):
    return Q(0 if i == 0 else 2 if s & 14 == 4 else 1)
primal(c, root, Q(1), Q(1))
for order in permutations(range(4)):
    def marginal(s, i):
        t = sum(1 << j for j in players(s) if order.index(j) < order.index(i))
        return c[t | (1 << i)]-c[t]
    primal(c, marginal, Q(1))
    counts["rooted orders"] += 1
check("negative controls", not dual(c, 1, 1, {}, {}, {}))
check("negative controls", not dual(c, 1, 1, {15: 1}, {15: 1}, {(1, 2, 0): 1}))
for category, n in sorted(counts.items()):
    print(f"{category}: {n}")
print("PASS", sum(counts.values()), "checks")
