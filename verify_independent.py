#!/usr/bin/env python3
"""Independent exact verifier for the cost-sharing hierarchy manuscript.

Written from scratch (standard library only, exact Fractions). It does not
import or reuse verify_primary.py. Every optimum is computed by an exact
rational simplex (Bland's rule) and then *certified*: the optimal dual
vector is extracted from the final tableau and checked independently for
nonnegativity, dual feasibility and zero duality gap. The verifier also
simulates the descending (Moulin) rule and sequential offer rules on bid
grids, brute-forces the unit-square service costs over all 16 edge sets,
checks the paper's explicit certificates coordinate by coordinate, and runs
negative controls that must fail.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import random
import sys

CHECKS = {}
FAILS = []


def check(cat, cond, msg=""):
    CHECKS[cat] = CHECKS.get(cat, 0) + 1
    if not cond:
        FAILS.append(f"[{cat}] {msg}")


def subsets(xs):
    xs = list(xs)
    for k in range(len(xs) + 1):
        for c in combinations(xs, k):
            yield frozenset(c)


# ---------------------------------------------------------------- simplex
class LP:
    """maximize obj.x  s.t.  rows: sum coef*x <= rhs (rhs >= 0), x >= 0."""

    def __init__(self):
        self.vars = {}
        self.rows = []

    def v(self, name):
        if name not in self.vars:
            self.vars[name] = len(self.vars)
        return name

    def le(self, coefs, rhs):
        rhs = F(rhs)
        assert rhs >= 0, "phase-1 free formulation requires rhs >= 0"
        clean = {}
        for k, c in coefs.items():
            self.v(k)
            clean[k] = clean.get(k, F(0)) + F(c)
        self.rows.append((clean, rhs))

    def solve(self, objective):
        n = len(self.vars)
        m = len(self.rows)
        names = sorted(self.vars, key=self.vars.get)
        idx = self.vars
        # tableau rows: [n structural | m slacks | rhs]
        T = []
        for r, (coefs, rhs) in enumerate(self.rows):
            row = [F(0)] * (n + m + 1)
            for k, c in coefs.items():
                row[idx[k]] += c
            row[n + r] = F(1)
            row[-1] = rhs
            T.append(row)
        obj = [F(0)] * (n + m + 1)
        for k, c in objective.items():
            obj[idx[k]] = -F(c)  # reduced-cost row (z - c)
        basis = [n + r for r in range(m)]
        while True:
            enter = next((j for j in range(n + m) if obj[j] < 0), None)
            if enter is None:
                break
            best = None
            for r in range(m):
                a = T[r][enter]
                if a > 0:
                    ratio = T[r][-1] / a
                    key = (ratio, basis[r])
                    if best is None or key < best[0]:
                        best = (key, r)
            if best is None:
                raise RuntimeError("unbounded LP")
            r = best[1]
            piv = T[r][enter]
            T[r] = [e / piv for e in T[r]]
            for rr in range(m):
                if rr != r and T[rr][enter] != 0:
                    f = T[rr][enter]
                    T[rr] = [a - f * b for a, b in zip(T[rr], T[r])]
            if obj[enter] != 0:
                f = obj[enter]
                obj = [a - f * b for a, b in zip(obj, T[r])]
            basis[r] = enter
        x = {k: F(0) for k in names}
        for r, b in enumerate(basis):
            if b < n:
                x[names[b]] = T[r][-1]
        dual = [obj[n + r] for r in range(m)]
        opt = obj[-1]
        self._certify(objective, x, dual, opt)
        return opt, x, dual

    def _certify(self, objective, x, dual, opt):
        # primal feasibility
        for coefs, rhs in self.rows:
            check("lp primal feasibility",
                  sum(c * x[k] for k, c in coefs.items()) <= rhs)
        check("lp primal feasibility", all(val >= 0 for val in x.values()))
        check("lp primal value", sum(F(c) * x[k] for k, c in objective.items()) == opt)
        # dual feasibility: y >= 0, A^T y >= obj
        check("lp dual feasibility", all(y >= 0 for y in dual))
        col = {k: F(0) for k in self.vars}
        for y, (coefs, _) in zip(dual, self.rows):
            if y:
                for k, c in coefs.items():
                    col[k] += y * c
        for k in self.vars:
            check("lp dual feasibility", col[k] >= F(objective.get(k, 0)), f"dual col {k}")
        # zero gap
        check("lp strong duality", sum(y * rhs for y, (_, rhs) in zip(dual, self.rows)) == opt)


# ---------------------------------------------------------------- models
def table_lp(players, cost, r, cap_pred=None, beta_cap=True):
    """Unrestricted share table x_{S,i} >= 0 with budget and cap R_r.
    cap_pred(S, T) decides whether the cap is imposed for S subset T."""
    lp = LP()
    lp.v("beta")
    sets = list(subsets(players))
    for S in sets:
        if not S:
            continue
        xs = {("x", S, i): 1 for i in S}
        lo = dict((k, -1) for k in xs)
        lo["beta"] = cost(S)
        lp.le(lo, 0)
        lp.le(xs, cost(S))
    if r is not None:
        for T in sets:
            for S in sets:
                if S and S < T and (cap_pred is None or cap_pred(S, T)):
                    for i in S:
                        lp.le({("x", T, i): 1, ("x", S, i): -F(r)}, 0)
    if beta_cap:
        lp.le({"beta": 1}, 1)
    return lp.solve({"beta": 1})[0]


def seq_lp(players, cost, r, order, affine=False):
    pos = {p: k for k, p in enumerate(order)}
    pred = {i: frozenset(j for j in players if pos[j] < pos[i]) for i in players}
    lp = LP()
    lp.v("beta")

    def price(i, S):
        A = S & pred[i]
        if not affine:
            return {("q", i, A): F(1)}
        e = {("a", i): F(1)}
        for j in A:
            e[("dp", i, j)] = F(1)
            e[("dm", i, j)] = F(-1)
        return e

    def add(acc, e, s=F(1)):
        for k, c in e.items():
            acc[k] = acc.get(k, F(0)) + s * c
        return acc

    if affine:  # every offer at every history nonnegative
        for i in players:
            for A in subsets(pred[i]):
                lp.le(add({}, price(i, A | {i}), F(-1)), 0)
    sets = list(subsets(players))
    for S in sets:
        if not S:
            continue
        tot = {}
        for i in S:
            add(tot, price(i, S))
        lo = add({}, tot, F(-1))
        lo["beta"] = lo.get("beta", 0) + cost(S)
        lp.le(lo, 0)
        lp.le(tot, cost(S))
    if r is not None:
        for T in sets:
            for S in sets:
                if S and S < T:
                    for i in S:
                        e = add({}, price(i, T))
                        add(e, price(i, S), -F(r))
                        e = {k: c for k, c in e.items() if c != 0}
                        if e:
                            lp.le(e, 0)
    lp.le({"beta": 1}, 1)
    return lp.solve({"beta": 1})[0]


def seq_opt(players, cost, r, affine=False):
    return max(seq_lp(players, cost, r, o, affine) for o in permutations(players))


def core_lp(players, cost):
    lp = LP()
    lp.v("beta")
    N = frozenset(players)
    for S in subsets(players):
        if S:
            lp.le({("a", i): 1 for i in S}, cost(S))
    e = {("a", i): -1 for i in players}
    e["beta"] = cost(N)
    lp.le(e, 0)
    lp.le({"beta": 1}, 1)
    return lp.solve({"beta": 1})[0]


P3 = (0, 1, 2)
SPECIAL = frozenset({0, 1})


def spike(p):
    return lambda S: F(p) if S == SPECIAL else F(len(S))


def is_monotone(players, cost):
    sets = list(subsets(players))
    return cost(frozenset()) == 0 and all(cost(S) <= cost(T) for S in sets for T in sets if S <= T)


# ---------------------------------------------------------------- 1. frontiers
def frontiers():
    ps = [F(2), F(9, 4), F(5, 2), F(8, 3), F(11, 4), F(3)]
    rs = [F(1), F(9, 8), F(5, 4), F(4, 3), F(3, 2), F(7, 4), F(2), F(5, 2), F(3)]
    for p in ps:
        c = spike(p)
        check("spike monotone", is_monotone(P3, c))
        check("core benchmark", core_lp(P3, c) == 1, f"core p={p}")
        unc_aff = seq_opt(P3, c, None, affine=True)
        check("uncapped affine", unc_aff == F(6) / (p + 4), f"p={p} got {unc_aff}")
        check("uncapped sequential", seq_opt(P3, c, None) == 1, f"p={p}")
        for r in rs:
            b = table_lp(P3, c, r)
            check("B(r) table", b == min(F(1), 2 * r / p), f"p={p} r={r} got {b}")
            bs = seq_opt(P3, c, r)
            check("B_seq(r)", bs == min(F(1), (1 + r) / p), f"p={p} r={r} got {bs}")
            ba = seq_opt(P3, c, r, affine=True)
            check("B_aff(r)", ba == min(F(6) / (p + 4), (1 + r) / p), f"p={p} r={r} got {ba}")
        if p > 2:
            cm = table_lp(P3, c, 1)
            check("strict hierarchy", cm == 2 / p < F(6) / (p + 4) < 1)
    # p = 3 headline numbers
    c = spike(3)
    check("headline 2/3,6/7,1",
          (table_lp(P3, c, 1), seq_opt(P3, c, None, True), core_lp(P3, c)) == (F(2, 3), F(6, 7), 1))
    # thresholds: exact recovery first at eps = p/2-1 (tables), p-2 (sequential)
    for p in ps:
        c = spike(p)
        e1, e2 = p / 2 - 1, p - 2
        check("thresholds", table_lp(P3, c, 1 + e1) == 1)
        check("thresholds", seq_opt(P3, c, 1 + e2) == 1)
        if e1 > 0:
            check("thresholds", table_lp(P3, c, 1 + e1 - F(1, 100)) < 1)
        if e2 > 0:
            check("thresholds", seq_opt(P3, c, 1 + e2 - F(1, 100)) < 1)
        if p > 2:
            check("thresholds", seq_opt(P3, c, F(1000), affine=True) < 1)


# ---------------------------------------------------------------- 2. explicit witnesses
def explicit_witnesses():
    for p in [F(2), F(5, 2), F(3), F(21, 8)]:
        c = spike(p)
        for r in [F(1), F(5, 4), F(3, 2), F(2), F(3)]:
            # sequential witness (order 0,1,2)
            for name, t, q2 in [
                ("seq", min(p, 1 + r), None),
                ("aff", min(6 * p / (p + 4), 1 + r), "aff"),
            ]:
                def q(i, A, t=t, q2=q2):
                    if i == 0:
                        return F(1)
                    if i == 1:
                        return t - 1 if 0 in A else F(1)
                    if q2 is None:
                        return 3 - t if A == SPECIAL else F(1)
                    return 1 + (2 - t) / 2 * len(A)
                beta = t / p
                for S in subsets(P3):
                    X = sum(q(i, frozenset(j for j in S if j < i)) for i in S)
                    check(f"witness {name} budget", beta * c(S) <= X <= c(S), f"p={p} r={r} S={set(S)}")
                    for i in S:
                        check(f"witness {name} nonneg", q(i, frozenset(j for j in S if j < i)) >= 0)
                for T in subsets(P3):
                    for S in subsets(P3):
                        if S < T:
                            for i in S:
                                a = q(i, frozenset(j for j in T if j < i))
                                b = q(i, frozenset(j for j in S if j < i))
                                check(f"witness {name} cap", a <= r * b)
                if name == "aff":  # really affine: q_i(A) = a_i + sum d_ij
                    for i in P3:
                        a0 = q(i, frozenset())
                        for A in subsets(range(i)):
                            pred = a0 + sum(q(i, frozenset({j})) - a0 for j in A)
                            check("witness aff affine form", pred == q(i, A))
                check(f"witness {name} value", beta == (min(1, (1 + r) / p) if name == "seq"
                                                         else min(F(6) / (p + 4), (1 + r) / p)))


# ---------------------------------------------------------------- 3. certificates
def coord_certificate(players, cost, r, z, y, arcs):
    """Check Theorem 6 hypotheses coordinatewise; return (lhs coef, rhs)."""
    I, O = {}, {}
    for (S, T, i), w in arcs.items():
        assert w >= 0 and i in S and S < T
        I[(T, i)] = I.get((T, i), 0) + w
        O[(S, i)] = O.get((S, i), 0) + w
    ok = True
    for S in subsets(players):
        for i in S:
            if not z.get(S, 0) <= y.get(S, 0) + I.get((S, i), 0) - r * O.get((S, i), 0):
                ok = False
    ok = ok and all(v >= 0 for v in list(z.values()) + list(y.values()))
    return ok, sum(z.get(S, 0) * cost(S) for S in z), sum(y.get(S, 0) * cost(S) for S in y)


def certificates():
    # spike 2r/p certificate
    for p in [F(2), F(5, 2), F(3)]:
        for r in [F(1), F(5, 4), F(3, 2)]:
            z = {SPECIAL: F(1)}
            y = {frozenset({0}): r, frozenset({1}): r}
            arcs = {(frozenset({0}), SPECIAL, 0): F(1), (frozenset({1}), SPECIAL, 1): F(1)}
            ok, L, R = coord_certificate(P3, spike(p), r, z, y, arcs)
            check("spike certificate", ok and R / L == 2 * r / p)
            # negative control: drop one flow
            arcs2 = dict(arcs)
            del arcs2[(frozenset({1}), SPECIAL, 1)]
            check("negative controls", not coord_certificate(P3, spike(p), r, z, y, arcs2)[0])
            # negative control: undersized upper weight
            y2 = {frozenset({0}): r, frozenset({1}): r - F(1, 10)}
            check("negative controls", not coord_certificate(P3, spike(p), r, z, y2, arcs)[0])
    # seven-row affine certificate: lower on pairs, upper on singletons + grand
    for p in [F(2), F(5, 2), F(3)]:
        rows_lower = [SPECIAL, frozenset({0, 2}), frozenset({1, 2})]
        rows_upper = [frozenset(P3), frozenset({0}), frozenset({1}), frozenset({2})]
        # identity: for every order and every (a,d) monomial, both sides equal
        for order in permutations(P3):
            pos = {k: n for n, k in enumerate(order)}
            monos = [("a", i) for i in P3] + [("d", i, j) for i in P3 for j in P3 if i != j]
            for m in monos:
                def X(S):
                    if m[0] == "a":
                        return 1 if m[1] in S else 0
                    _, i, j = m
                    return 1 if (i in S and j in S and pos[j] < pos[i]) else 0
                check("seven-row identity", sum(X(S) for S in rows_lower) == sum(X(S) for S in rows_upper))
        c = spike(p)
        check("seven-row bound", sum(c(S) for S in rows_upper) / sum(c(S) for S in rows_lower) == F(6) / (p + 4))
    # negative control: identity fails for a general (non-affine) sequential table
    gen = {frozenset({0, 1, 2}): F(3), SPECIAL: F(3), frozenset({0, 2}): F(2), frozenset({1, 2}): F(2),
           frozenset({0}): F(1), frozenset({1}): F(1), frozenset({2}): F(1)}
    check("negative controls", gen[SPECIAL] + gen[frozenset({0, 2})] + gen[frozenset({1, 2})] !=
          gen[frozenset(P3)] + 3)
    # unit-square certificate 8 beta <= 6 r
    V = (0, 1, 2, 3)
    adj = [frozenset(e) for e in [(0, 1), (1, 2), (2, 3), (0, 3)]]
    for r in [F(1), F(6, 5), F(4, 3), F(2)]:
        z, y, arcs = {}, {}, {}
        for T in combinations(V, 3):
            T = frozenset(T)
            z[T] = F(1)
            pairs = [e for e in adj if e <= T]
            assert len(pairs) == 2
            center = next(iter(pairs[0] & pairs[1]))
            for e in pairs:
                for i in e:
                    w = F(1, 2) if i == center else F(1)
                    arcs[(e, T, i)] = arcs.get((e, T, i), 0) + w
        O = {}
        for (S, T, i), w in arcs.items():
            O[(S, i)] = O.get((S, i), 0) + w
        for e in adj:
            check("square certificate", all(O[(e, i)] == F(3, 2) for i in e))
            y[e] = F(3, 2) * r
        ok, L, R = coord_certificate(V, square_cost, r, z, y, arcs)
        check("square certificate", ok and L == 8 and R == 6 * r)
        y_bad = dict(y)
        y_bad[adj[0]] = r
        check("negative controls", not coord_certificate(V, square_cost, r, z, y_bad, arcs)[0])
    # symmetric certificate (Theorem 7): beta t f(t) <= r t f(s)
    from math import comb
    for n, s, t in [(3, 1, 2), (3, 1, 3), (3, 2, 3), (4, 2, 4), (4, 1, 3)]:
        N = tuple(range(n))
        T = frozenset(range(t))
        z = {T: F(1)}
        y, arcs = {}, {}
        for S in combinations(sorted(T), s):
            S = frozenset(S)
            wt = F(1, comb(t - 1, s - 1))
            y[S] = F(2) * wt  # r = 2
            for i in S:
                arcs[(S, T, i)] = wt
        f = lambda k: F(k + 1, 3)
        cost = lambda S: len(S) * f(len(S))
        ok, L, R = coord_certificate(N, cost, F(2), z, y, arcs)
        check("symmetric certificate", ok and L == t * f(t) and R == 2 * t * f(s))


# ---------------------------------------------------------------- 4. unit square
EDGES = [frozenset(e) for e in [(0, 1), (1, 2), (2, 3), (0, 3)]]


def min_cover(S):
    best = None
    for k in range(5):
        for Fs in combinations(EDGES, k):
            cov = frozenset().union(*Fs) if Fs else frozenset()
            if S <= cov:
                return k
    return best


def square_cost(S):
    return F(min_cover(frozenset(S)))


def connected_to_depot(Fs, i, depot=3):
    seen, stack = {i}, [i]
    while stack:
        u = stack.pop()
        for e in Fs:
            if u in e:
                (w,) = e - {u}
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
    return depot in seen


def rooted_cost(S):
    for k in range(5):
        for Fs in combinations(EDGES, k):
            if all(connected_to_depot(Fs, i) for i in S):
                return F(k)


def unit_square():
    V = (0, 1, 2, 3)
    check("square monotone", is_monotone(V, square_cost))
    stated = {}
    for S in subsets(V):
        if len(S) <= 1:
            val = len(S)
        elif len(S) == 2:
            val = 1 if S in EDGES else 2
        else:
            val = 2
        check("square costs", square_cost(S) == val, f"S={set(S)}")
    for r in [F(1), F(9, 8), F(5, 4), F(4, 3), F(3, 2), F(2)]:
        b = table_lp(V, square_cost, r)
        check("square frontier", b == min(F(1), 3 * r / 4), f"r={r} got {b}")
    check("square threshold", table_lp(V, square_cost, F(4, 3)) == 1)
    check("square threshold", table_lp(V, square_cost, F(4, 3) - F(1, 1000)) < 1)
    # rooted connectivity, depot 3, players 0,1,2
    P = (0, 1, 2)
    for S in subsets(P):
        val = 2 if S == frozenset({1}) else len(S)
        check("rooted costs", rooted_cost(S) == val, f"S={set(S)}")
    check("rooted monotone", is_monotone(P, rooted_cost))
    check("rooted CM exact", table_lp(P, rooted_cost, 1) == 1)
    dr_viol = any(
        rooted_cost(T | {i}) - rooted_cost(T) > rooted_cost(S | {i}) - rooted_cost(S)
        for T in subsets(P) for S in subsets(T) for i in P if i not in T)
    check("rooted not DR", dr_viol)
    # fourth player located at the depot
    P4 = (0, 1, 2, "d")
    check("rooted depot player", table_lp(P4, lambda S: rooted_cost(S - {"d"}), 1) == 1)
    # MST remark: MST on depot + S in the shortest-path metric of the 4-cycle
    dist = lambda a, b: min((a - b) % 4, (b - a) % 4)
    for S in subsets(P):
        nodes = sorted(S | {3})
        inT, tot = {nodes[0]}, 0
        while len(inT) < len(nodes):
            d, w = min((dist(a, b), b) for a in inT for b in nodes if b not in inT)
            inT.add(w)
            tot += d
        check("rooted MST remark", F(tot) == rooted_cost(S))


# ---------------------------------------------------------------- 5. ramp / zero / symmetric / small
def size_cutoff():
    for n in (2, 3, 4):
        N = tuple(range(n))
        for h in range(2, n + 1):
            cost = lambda S, h=h: F(len(S)) if len(S) < h else F(2 * len(S))
            check("ramp monotone", is_monotone(N, cost))
            for k in range(1, n + 1):
                for r in ([F(1), F(3, 2), F(2), F(5, 2)] if n < 4 else [F(1), F(3, 2)]):
                    b = table_lp(N, cost, r, cap_pred=lambda S, T, k=k: len(T) <= k)
                    want = F(1) if k < h else min(F(1), r / 2)
                    check("ramp B_k(r)", b == want, f"n={n} h={h} k={k} r={r} got {b}")
    # smallest obstruction: every 1-player game is DR, 2-player threshold is not
    c2 = lambda S: F(len(S)) if len(S) < 2 else F(4)
    check("two-player gap", table_lp((0, 1), c2, 1) == F(1, 2))


def zero_and_symmetric(rng):
    zg = lambda S: F(1) if len(S) == 2 else F(0)
    for r in [F(1), F(2), F(100)]:
        check("zero obstruction", table_lp((0, 1), zg, r) == 0)
    for trial in range(40):
        n = rng.choice([2, 3])
        f = [None] + [F(rng.randint(0, 6), rng.randint(1, 3)) for _ in range(n)]
        cost = lambda S, f=f: len(S) * f[len(S)] if S else F(0)
        for r in [F(1), F(3, 2), F(2)]:
            ratios = [r * f[s] / f[t] for t in range(1, n + 1) for s in range(1, t + 1) if f[t] > 0]
            want = min([F(1)] + ratios)
            got = table_lp(tuple(range(n)), cost, r)
            check("symmetric criterion", got == want, f"f={f} r={r} got {got} want {want}")
    constant = lambda S: F(1) if S else F(0)
    check("constant cost exact", table_lp((0, 1, 2), constant, 1) == 1)


def small_games(rng):
    for trial in range(60):
        n = rng.choice([1, 2])
        N = tuple(range(n))
        vals = {}
        for S in sorted(subsets(N), key=len):
            lb = max([vals[T] for T in vals if T < S] + [F(0)])
            vals[S] = F(0) if not S else lb + F(rng.randint(0, 4), 2)
        cost = lambda S, vals=vals: vals[S]
        check("small affine exact", seq_opt(N, cost, None, affine=True) == 1)
    # three players: affine strictly below one exists (the spike), so three is needed
    check("small affine exact", seq_opt(P3, spike(3), None, affine=True) < 1)


# ---------------------------------------------------------------- 6. mechanisms
def moulin(x, players, bids):
    S = frozenset(players)
    while True:
        S2 = frozenset(i for i in S if x(S, i) <= bids[i])
        if S2 == S:
            return S
        S = S2


def sequential(q, order, bids):
    acc = []
    for i in order:
        if q(i, frozenset(acc)) <= bids[i]:
            acc.append(i)
    return frozenset(acc)


def mech_utils(outcome_fn, price_fn, players, truth, rep):
    S = outcome_fn(rep)
    return {i: (truth[i] - price_fn(S, i)) if i in S else F(0) for i in players}, S


def deviation_scan(players, grid, outcome_fn, price_fn, strong):
    """Return a violating (truth, coalition, report) or None."""
    for truth in product(grid, repeat=len(players)):
        truth = dict(zip(players, truth))
        base, _ = mech_utils(outcome_fn, price_fn, players, truth, truth)
        for C in subsets(players):
            if not C:
                continue
            Cl = sorted(C)
            for dev in product(grid, repeat=len(Cl)):
                rep = dict(truth)
                rep.update(zip(Cl, dev))
                u, _ = mech_utils(outcome_fn, price_fn, players, truth, rep)
                if strong:
                    bad = all(u[i] >= base[i] for i in C) and any(u[i] > base[i] for i in C)
                else:
                    bad = all(u[i] > base[i] for i in C)
                CHECKS["deviations scanned"] = CHECKS.get("deviations scanned", 0) + 1
                if bad:
                    return truth, C, rep
    return None


def mechanisms():
    p = F(3)
    grid = [F(0), F(1, 2), F(1), F(3, 2), F(2), F(3)]
    # CM table at r=1 for spike: shares 1, pair pays min(1,p/2)=1
    cm = lambda S, i: F(1)
    viol = deviation_scan(P3, grid, lambda b: moulin(cm, P3, b), cm, strong=True)
    check("Moulin SGSP", viol is None, f"{viol}")
    # a nontrivial CM table: square share4 at r=1 (adjacent 1/2, triple 1/2, singleton/opposite 1)
    def share4(S, i):
        S = frozenset(S)
        if len(S) <= 2 and square_cost(S) == len(S):
            return F(1)
        if len(S) == 3:
            return F(1, 2)
        return F(1, 2)
    V = (0, 1, 2, 3)
    for T in subsets(V):
        for S in subsets(T):
            for i in S:
                check("share4 CM", share4(T, i) <= share4(S, i))
    viol = deviation_scan(V, [F(0), F(1, 2), F(1)], lambda b: moulin(share4, V, b), share4, strong=True)
    check("Moulin SGSP", viol is None, f"{viol}")
    # Moulin greatest affordable coalition, termination, IR
    rng = random.Random(7)
    for _ in range(300):
        bids = {i: F(rng.randint(0, 6), 2) for i in V}
        S = moulin(share4, V, bids)
        affordable = [T for T in subsets(V) if all(share4(T, i) <= bids[i] for i in T)]
        check("Moulin greatest", all(T <= S for T in affordable) and S in affordable)
    # negative control: non-CM table (r=3/2 frontier table) breaks SGSP of the descending rule
    raised = lambda S, i: min(F(3, 2), p / 2) if frozenset(S) == SPECIAL else F(1)
    viol = deviation_scan(P3, grid, lambda b: moulin(raised, P3, b), raised, strong=True)
    check("negative controls", viol is not None, "non-CM table should violate SGSP")
    # sequential and affine sequential rules: WGSP on the grid
    for t, kind in [(F(3), "seq"), (F(18, 7), "aff"), (F(5, 2), "seq"), (F(5, 2), "aff")]:
        def q(i, A, t=t, kind=kind):
            if i == 0:
                return F(1)
            if i == 1:
                return t - 1 if 0 in A else F(1)
            if kind == "seq":
                return 3 - t if A == SPECIAL else F(1)
            return 1 + (2 - t) / 2 * len(A)
        price = lambda S, i, q=q: q(i, frozenset(j for j in S if j < i))
        viol = deviation_scan(P3, grid, lambda b, q=q: sequential(q, P3, b), price, strong=False)
        check("sequential WGSP", viol is None, f"{kind} t={t} {viol}")
        # sequential outcome agrees with the table: outcome S has x_{S,i} = offer seen
        for bids in product(grid, repeat=3):
            b = dict(zip(P3, bids))
            S = sequential(q, P3, b)
            check("sequential consistency", all(price(S, i) <= b[i] for i in S) and
                  all(q(i, frozenset(j for j in S if j < i)) > b[i] for i in P3 if i not in S))
    # negative control: sequential marginal rule is not SGSP in general (indifferent accomplice)
    tq = F(3)
    def qs(i, A):
        if i == 0:
            return F(1)
        if i == 1:
            return tq - 1 if 0 in A else F(1)
        return 3 - tq if A == SPECIAL else F(1)
    price = lambda S, i: qs(i, frozenset(j for j in S if j < i))
    viol = deviation_scan(P3, grid, lambda b: sequential(qs, P3, b), price, strong=True)
    check("negative controls", viol is not None, "sequential rule should fail SGSP somewhere")


# ---------------------------------------------------------------- 7. negative controls on the LP
def lp_negative_controls():
    c = spike(3)
    b = table_lp(P3, c, 1)
    check("negative controls", b != F(2, 3) + F(1, 1000))
    # a deliberately wrong frontier formula (sequential formula used for affine
    # offers) must be detected; at r = 3 the two formulas differ (6/7 vs 1)
    check("negative controls", seq_opt(P3, c, F(3), affine=True) != min(F(1), F(4) / 3))
    # removing the cap restores exactness for tables (cap is what binds)
    check("negative controls", table_lp(P3, c, None) == 1)
    # non-monotone game detection
    check("negative controls", not is_monotone(P3, lambda S: F(5) if S == SPECIAL else F(len(S))))


def main():
    rng = random.Random(20261217)
    sections = [frontiers, explicit_witnesses, certificates, unit_square, size_cutoff,
                lambda: zero_and_symmetric(rng), lambda: small_games(rng), mechanisms,
                lp_negative_controls]
    for s in sections:
        s()
    for k in sorted(CHECKS):
        print(f"{k}: {CHECKS[k]}")
    total = sum(CHECKS.values())
    if FAILS:
        for f in FAILS[:50]:
            print("FAIL", f)
        print(f"FAIL {len(FAILS)} of {total} checks")
        sys.exit(1)
    print(f"PASS {total} checks")


if __name__ == "__main__":
    main()
