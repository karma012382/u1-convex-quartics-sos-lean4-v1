import ast, json, os, sys, time
from itertools import product, combinations_with_replacement, permutations
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))

class Reject(Exception):
    pass

def need(ok, msg):
    if not ok:
        raise Reject(msg)

class F:
    __slots__ = ("n", "d")

    def __init__(s, n, d=1):
        g = gcd(n, d)
        if d < 0:
            g = -g
        s.n, s.d = n // g, d // g

    def __add__(a, b): b = fr(b); return F(a.n * b.d + b.n * a.d, a.d * b.d)
    def __sub__(a, b): b = fr(b); return F(a.n * b.d - b.n * a.d, a.d * b.d)
    def __mul__(a, b): b = fr(b); return F(a.n * b.n, a.d * b.d)
    def __neg__(a): return F(-a.n, a.d)
    def over(a, b): b = fr(b); return F(a.n * b.d, a.d * b.n)
    def __eq__(a, b): b = fr(b); return a.n == b.n and a.d == b.d
    def __lt__(a, b): b = fr(b); return a.n * b.d < b.n * a.d
    def __le__(a, b): b = fr(b); return a.n * b.d <= b.n * a.d
    def __gt__(a, b): return fr(b) < a
    def __ge__(a, b): return fr(b) <= a
    __radd__, __rmul__ = __add__, __mul__
    def __rsub__(a, b): return fr(b) - a
    def __repr__(a): return f"{a.n}/{a.d}" if a.d != 1 else str(a.n)

def fr(x):
    return x if isinstance(x, F) else F(x)

def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0)) for j in range(len(B[0]))] for i in range(len(A))]

def transpose(A):
    return [list(r) for r in zip(*A)]

def charpoly(A):
    """Faddeev-LeVerrier, coefficients from the top degree down."""
    n = len(A)
    c, M = [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = [[M[i][j] + (c[-1] if i == j else F(0)) for j in range(n)] for i in range(n)]
        M = matmul(A, M)
        c.append((-sum((M[i][i] for i in range(n)), F(0))).over(k))
    return c

def is_psd(A):
    """Symmetric rational matrix: elimination with zero pivots allowed only on zero rows."""
    A = [[fr(x) for x in r] for r in A]
    n = len(A)
    for p in range(n):
        if A[p][p] < 0:
            return False
        if A[p][p] == 0:
            if any(not A[p][j] == 0 for j in range(p, n)):
                return False
            continue
        for i in range(p + 1, n):
            t = A[i][p].over(A[p][p])
            for j in range(p, n):
                A[i][j] = A[i][j] - t * A[p][j]
    return True

def cm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def cj(a): return (a[0], -a[1])
def ca(a, b): return (a[0] + b[0], a[1] + b[1])
def cn(a): return a[0] * a[0] + a[1] * a[1]

def csum(it):
    r = (0, 0)
    for x in it:
        r = ca(r, x)
    return r

class Rng:
    """small integer generator, fixed seed"""
    def __init__(s, seed): s.x = seed
    def __call__(s, lo, hi):
        s.x = (s.x * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return lo + (s.x >> 33) % (hi - lo + 1)

def canon_W(m, rng):
    """random Hermitian W on C^m x C^m with W = SWS (integers)"""
    idx = [(i, j) for i in range(m) for j in range(i, m)]
    H = {}
    for a, p in enumerate(idx):
        for b, q in enumerate(idx):
            if a == b:
                H[p, q] = (rng(-4, 4), 0)
            elif a < b:
                H[p, q] = (rng(-3, 3), rng(-3, 3))
                H[q, p] = cj(H[p, q])
    s = lambda i, j: (min(i, j), max(i, j))
    return lambda i, j, k, l: H[s(i, j), s(k, l)]

def B_of(W, m, X, Y):
    """tr W (X x Y) = sum W[ij,kl] X[k][i] Y[l][j]"""
    return csum(cm(cm(W(i, j, k, l), X[k][i]), Y[l][j]) for i in range(m) for j in range(m) for k in range(m) for l in range(m))

def outer(x, y):
    return [[cm(a, cj(b)) for b in y] for a in x]

def f_of(W, m, z):
    P = outer(z, z)
    r = B_of(W, m, P, P)
    need(r[1] == 0, "quartic is not real")
    return r[0]

def g1_plane(bad):
    """phase average s^4 f(x) + 4 s^2 t^2 B + t^4 f(y); directional second derivative 12,12,-16"""
    rng, n = Rng(11), 0
    ph = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    c4 = 3 if bad else 4
    for m in (1, 2, 3):
        for _ in range(8):
            W = canon_W(m, rng)
            x = [(rng(-2, 2), rng(-2, 2)) for _ in range(m)]
            y = [(rng(-2, 2), rng(-2, 2)) for _ in range(m)]
            b = B_of(W, m, outer(x, x), outer(y, y))
            b2 = B_of(W, m, outer(y, y), outer(x, x))
            need(b == b2 and b[1] == 0, "B is real and symmetric")
            fx, fy = f_of(W, m, x), f_of(W, m, y)
            for s, t in ((1, 1), (2, 1), (1, 3)):
                tot = 0
                for w in ph:
                    z = [ca((s * a[0], s * a[1]), cm((t * w[0], t * w[1]), c)) for a, c in zip(x, y)]
                    tot += f_of(W, m, z)
                need(tot == 4 * (s ** 4 * fx + c4 * s * s * t * t * b[0] + t ** 4 * fy), "phase average")
                n += 1
    for a, b, c, s, t in product((0, 1, 3), (0, 1, 2), (0, 2), (1, 2), (1, 3)):
        g = lambda h: a * (s + h * s) ** 4 + 4 * b * ((s + h * s) * (t - h * t)) ** 2 + c * (t - h * t) ** 4
        u, v = g(1) + g(-1) - 2 * g(0), g(2) + g(-2) - 2 * g(0)
        need((16 * u - v) == 2 * (12 * a * s ** 4 + 12 * c * t ** 4 - 16 * b * s * s * t * t) * 6 // 1 and (16 * u - v) % 12 == 0, "directional derivative")
        n += 1
    return n

def g2_moment(bad):
    """E (uu*)x(uu*) = 2 S/(a(a+1)); own finite proof: three orthonormal bases of C^2 average exactly"""
    n = 0
    for a in range(1, 9):
        d, h, den = 2, 1, a * (a + 1)
        need(a * d + a * (a - 1) * h == den and 4 * d == 2 * d + 4 * h, "sphere moments")
        n += 1
    six = [((1, 0), (0, 0), 4), ((0, 0), (1, 0), 4), ((1, 0), (1, 0), 1), ((1, 0), (-1, 0), 1), ((1, 0), (0, 1), 1), ((1, 0), (0, -1), 1)]
    for i, j, k, l in product(range(2), repeat=4):
        tot = csum((w * v[0], w * v[1]) for p, q, w in six for z in [(p, q)] for v in [cm(cm(z[i], z[j]), cj(cm(z[k], z[l])))])
        S2 = (i == k and j == l) + (i == l and j == k)
        need(tot == (4 * S2, 0), "six vectors")
        n += 1
    for a in range(2, 9):
        f = [3 * i + 1 for i in range(a)]
        Bij = lambda i, j: i + j
        off = sum(Bij(i, j) for i in range(a) for j in range(i))
        Phi = sum(f) + 2 * off
        lhs = sum((f[i] + f[j]) - 4 * Bij(i, j) for i in range(a) for j in range(i))
        need(lhs == (a + 1) * sum(f) - 2 * Phi, "counting identity")
        n += 1
    for m in range(1, 12):
        K, kap = F(3 * m, m + 1), F(2 * m - 1, 4 * m + 1)
        need((K - 1).over(K + 1) == kap, "kappa")
        need(1 - 2 * kap == F(4 if bad else 3, 4 * m + 1), "gap 3/(4m+1)")
        need(3 * kap - 1 == F(2 * m - 4, 4 * m + 1), "three slots")
        for a in range(1, m + 1):
            for b in range(1, m + 1):
                need(F(9 * a * b, (a + 1) * (b + 1)) <= K * K, "support dimensions")
        n += 1
    return n

def g3_rows(bad):
    """J s = c s, spectra of C F and Pi J Pi, C = Z Pi Z^T"""
    n = 0
    for uu, vv, uv in product((0, 1, 5), (0, 2, 7), (-3, 0, 4)):
        for m in (1, 2, 7):
            K, k = F(3 * m, m + 1), F(2 * m - 1, 4 * m + 1)
            lhs = F(uu + vv - 2 * uv) + k * (uu + vv + 2 * uv)
            need(lhs == (1 - k) * (K * (uu + vv) - 2 * uv), "identity (2)")
            n += 1
    rng = Rng(5)
    for trial in range(6):
        k, dim = 4, 3
        r = [rng(1, 3) for _ in range(k)]
        N2 = sum(x * x for x in r)
        Xs = [[rng(-3, 3) for _ in range(dim)] for _ in range(k)]
        Fm = [[F(rng(-3, 3)) for _ in range(dim)] for _ in range(dim)]
        Fm = [[Fm[i][j] + Fm[j][i] for j in range(dim)] for i in range(dim)]
        p = [F(x * x, N2) for x in r]
        A = [sum((p[i] * Xs[i][a] for i in range(k)), F(0)) for a in range(dim)]
        M = [[sum((p[i] * Xs[i][a] * Xs[i][b] for i in range(k)), F(0)) for b in range(dim)] for a in range(dim)]
        C = [[M[a][b] - A[a] * A[b] for b in range(dim)] for a in range(dim)]
        Bx = [[sum((Fm[a][b] * Xs[i][a] * Xs[j][b] for a in range(dim) for b in range(dim)), F(0)) for j in range(k)] for i in range(k)]
        J = [[Bx[i][j] * p[j] for j in range(k)] for i in range(k)]
        Pi = [[F(int(i == j)) - p[j] for j in range(k)] for i in range(k)]
        L = charpoly(matmul(matmul(Pi, J), Pi))
        R = charpoly(matmul(C, Fm))
        if bad:
            R[1] = R[1] + 1
        need(L == R + [F(0)] * (k - dim), "nonzero spectra agree")
        n += 1
    for b, c in (([[0, 1, 1], [1, 0, 1], [1, 1, 0]], F(2, 3)), ([[2, 1, 0], [1, 1, 1], [0, 1, 2]], F(1))):
        k = 3
        J = [[F(x, 3) for x in r] for r in b]
        Pi = [[F(int(i == j)) - F(1, 3) for j in range(k)] for i in range(k)]
        cJ, cP = charpoly(J), charpoly(matmul(matmul(Pi, J), Pi))
        lhs = cJ + [F(0)]
        rhs = [x - c * y for x, y in zip(cP + [F(0)], [F(0)] + cP)]
        need(lhs == rhs, "projection removes the eigenvalue c")
        n += 1
    return n

def g4_rank(bad):
    """truncation inequality, singular covariance example, null space of S0 = F + 2H"""
    n = 0
    for q in range(1, 13):
        for p in range(-q, q + 1):
            t = F(p, q)
            neg = -t if t < 0 else F(0)
            pos = t if 0 <= t else F(0)
            need(neg <= (1 - t).over(2) and pos - neg == t, "max(-t,0) <= (1-t)/2")
            n += 1
    for k in range(1, 40):
        H = [[F(1, k), F(-1, 2)], [F(-1, 2), F(k, 4)]]
        G = [[F(1, k), F(1, 2)], [F(1, 2), F(k, 4)]]
        need(is_psd(H) and is_psd(G) and H[0][0] == F(1, k), "approaching sequence")
        n += 1
    need(not any(is_psd([[F(0), F(a, 3)], [F(a, 3), F(9)]]) and is_psd([[F(0), F(a, 3) + 1], [F(a, 3) + 1, F(9)]]) for a in range(-9, 10)), "H11 = 0 impossible")
    E = [[F(1), F(2), F(0)], [F(0), F(1), F(-1)], [F(1), F(0), F(1)]]
    T = [F(-1, 2), F(1, 3), F(-1)]
    conj_ = lambda d: matmul(matmul(E, [[d[i] if i == j else F(0) for j in range(3)] for i in range(3)]), transpose(E))
    Fm, H = conj_(T), conj_([(1 - t).over(2) for t in T])
    H1 = conj_([-t if t < 0 else F(0) for t in T])
    if bad:
        H1[0][0] = H1[0][0] - 1
    sub = lambda X, Y: [[a - b for a, b in zip(r, s)] for r, s in zip(X, Y)]
    add = lambda X, Y: [[a + b for a, b in zip(r, s)] for r, s in zip(X, Y)]
    need(is_psd(H1) and is_psd(sub(H, H1)) and is_psd(add(Fm, H1)), "recovered H'")
    det = -charpoly(H1)[3]
    need(det == 0, "rank of H' is two")
    return n + 2

def g5_axis(bad):
    """tangent inequality gives d > 0 and d^2 - h^2 >= -l > tau; the square alone does not fix the sign"""
    n = 0
    for s, l, h2, u in product((1, 2, 3), (-1, -2, -5), (0, 1, 4), (0, 1, 3)):
        d = F(h2 + s * s - l + u, 2 * s)
        need(0 < d, "d > 0")
        lhs = d * d - h2
        need(lhs == (d - s) * (d - s) - l + u, "completed square") if not bad else need(lhs == (d - s) * (d - s) + l, "completed square")
        need(F(-l) <= lhs, "uniform gap")
        need((-d) * (-d) - h2 == lhs, "sign is invisible in (5)")
        n += 1
    return n

def g6_factor(bad):
    """with r rows, r > m allowed; block criterion and phases; partial transpose pairing"""
    n = 0
    rng = Rng(3)
    for m, r in ((1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (2, 4), (3, 6)):
        for _ in range(12):
            A = [[(rng(-2, 2), rng(-2, 2)) for _ in range(m)] for _ in range(r)]
            B = [[(rng(-2, 2), rng(-2, 2)) for _ in range(m)] for _ in range(r)]
            z = [(rng(-2, 2), rng(-2, 2)) for _ in range(m)]
            a = [csum(cm(A[i][k], z[k]) for k in range(m)) for i in range(r)]
            b = [csum(cm(B[i][k], z[k]) for k in range(m)) for i in range(r)]
            na, nb = sum(map(cn, a)), sum(map(cn, b))
            ab = csum(cm(cj(x), y) for x, y in zip(a, b))
            top = min(m, r) if bad else r
            lag = sum(cn(ca(cm(a[i], b[j]), tuple(-x for x in cm(a[j], b[i])))) for j in range(top) for i in range(j))
            need((na + nb) ** 2 - 4 * cn(ab) == (na - nb) ** 2 + 4 * lag, "factorisation (7)")
            n += 1
    for _ in range(20):
        L = [[(0, 0)] * 2 for _ in range(2)]
        L[0][0], L[1][1] = (rng(-3, 3), 0), (rng(-3, 3), 0)
        L[0][1] = (rng(-3, 3), rng(-3, 3))
        L[1][0] = cj(L[0][1])
        z = [(rng(-3, 3), rng(-3, 3)) for _ in range(2)]
        val = csum(cm(cm(L[i][l], cj(L[k][j])), cm(cm(cj(z[i]), cj(z[j])), cm(z[k], z[l]))) for i, j, k, l in product(range(2), repeat=4))
        q = csum(cm(cm(cj(z[i]), L[i][j]), z[j]) for i in range(2) for j in range(2))
        need(q[1] == 0 and val == (q[0] ** 2, 0), "partial transpose pairing")
        n += 1
    for _ in range(20):
        a, b, c = rng(-3, 3), rng(-3, 3), (rng(-3, 3), rng(-3, 3))
        X = [[(a, 0), c], [cj(c), (b, 0)]]
        S2 = lambda i, j, k, l: ((i == k and j == l) + (i == l and j == k), 0)
        v = B_of(S2, 2, X, X)
        need(v == ((a + b) ** 2 + a * a + b * b + 2 * cn(c), 0), "form of |z|^4")
        n += 1
    return n

def g7_blocks(bad):
    """block constants, axis, fixed-section example, all with integer numerators"""
    x = F(203, 500)
    a, b = 1 - 2 * x, (2 * (1 - x)).over(3)
    need((a, b) == (F(94, 500), F(198, 500)), "a, b")
    need(36 * a * b - 16 * x * x == F(668, 15625), "convexity discriminant")
    T = [[a, x, x], [x, b, b.over(2)], [x, b.over(2), b]]
    vec = lambda v: [sum((T[i][j] * v[j] for j in range(3)), F(0)) for i in range(3)]
    need(vec((1, 1, 1)) == [F(1)] * 3 and vec((2, -1, -1)) == [F(-109, 500) * t for t in (2, -1, -1)], "eigenvectors")
    need(vec((0, 1, -1)) == [b.over(2) * t for t in (0, 1, -1)] and 0 < x and 0 < b, "one negative direction on Herm_3")
    w = F(109, 500) * F(4, 6)
    need(w == F(109, 750) and w - F(1, 7) == F(13, 5250) and w - F(1, 6) == F(-8, 375), "weighted constant")
    q = F(2, 5) if not bad else F(1, 3)
    need(3 * q * q + 3 * q * q + F(1, 25) == 1, "axis has unit length")
    need(q * q - w == F(11, 750), "room in each block")
    for t in product((0, 1, 2), repeat=3):
        R1, R2, R3 = t
        lhs = F(R1 * R1 + R2 * R2, 3) + R3 * R3 - F((2 * R1 + 2 * R2 + R3) ** 2, 25)
        need(lhs == F((R1 - R2) ** 2, 6) + F((R1 + R2 - 12 * R3) ** 2, 150), "rest of the axis")
    big = [[F(0)] * 7 for _ in range(7)]
    for o in (0, 3):
        for i in range(3):
            for j in range(3):
                big[o + i][o + j] = T[i][j]
    big[6][6] = F(1)
    dv = [F(2, 5)] * 6 + [F(1, 5)]
    rest = [[big[i][j] - dv[i] * dv[j] for j in range(7)] for i in range(7)]
    neg = [[F(0)] * 7 for _ in range(7)]
    for o in (0, 3):
        for i, u in enumerate((2, -1, -1)):
            for j, v in enumerate((2, -1, -1)):
                neg[o + i][o + j] = F(109, 500) * F(u * v, 6)
    need(is_psd([[rest[i][j] + neg[i][j] for j in range(7)] for i in range(7)]), "positive part minus d d^T")
    need(all(F(0) <= dv[i] * dv[j] - neg[i][j] for i in range(7) for j in range(7)), "nonnegative coefficients")
    cp = charpoly(big)
    need(sum(1 for i in range(7) if cp[i].n * cp[i + 1].n < 0) == 5 and not cp[7] == 0, "inertia (5,2) on the diagonal part")
    B = lambda i, j: F((2, 3)[i]) if i == j else F(1, 2)
    r = [(B(0, i) + B(1, i)).over(2) for i in (0, 1)]
    need(r == [F(5, 4), F(7, 4)], "section values")
    c = [F(1).over(v) for v in r]
    rows = [sum((c[i] * c[j] * B(i, j) for j in (0, 1)), F(0)).over(2) for i in (0, 1)]
    need(rows[0] - rows[1] == F(184, 1225), "row sums differ")
    return 40

def cover_774(bad):
    """own certificate for p'bp + (333/2000)|p|^4 >= 0 on the six-variable polytope"""
    C = json.load(open(os.path.join(HERE, "cert_m6.json"), encoding="utf-8"), parse_float=lambda s: (_ for _ in ()).throw(Reject("not an integer")))
    SC, D, V, cuts = C["scale"], C["den"], [tuple(v) for v in C["points"]], [tuple(c) for c in C["cuts"]]
    need(all(type(x) is int for v in V for x in v) and all(type(x) is int for v in cuts for x in v), "integers")
    pts = set()
    for a in range(1, 7):
        for b in range(7 - a):
            r = 6 - a - b
            if r == 0 and a == b:
                pts.add((D,) * a + (-D,) * b)
            elif r > 0 and abs(b - a) < r:
                need((b - a) * D % r == 0, "denominator")
                pts.add((D,) * a + ((b - a) * D // r,) * r + (-D,) * b)
    need(set(V[:7]) == pts and len(pts) == 7, "seven vertices")
    facets = [frozenset(k for k in range(7) if V[k][i] == (V[k] + (-D,))[i + 1]) for i in range(6)]

    def pull(face, dim):
        """cones from the first vertex of the face over its facets that miss that vertex"""
        if len(face) == dim + 1:
            return [face]
        apex = min(face)
        subs = {face & g for g in facets if apex not in g and face & g}
        subs = [s for s in subs if not any(s < t for t in subs)]
        return [t | {apex} for s in subs for t in pull(s, dim - 1)]
    roots = [tuple(r) for r in C["roots"]]
    need(sorted(sorted(s) for s in pull(frozenset(range(7)), 4)) == sorted(sorted(r) for r in roots), "starting simplices")
    leaves, todo, it = [], list(reversed(roots)), iter(C["tree"])
    while todo:
        s = todo.pop()
        nd = next(it)
        if nd == 0:
            leaves.append(s)
            continue
        a, b, k = nd
        need(a in s and b in s and a != b and all(2 * V[k][i] == V[a][i] + V[b][i] for i in range(6)), "midpoint")
        todo.append(tuple(k if x == b else x for x in s))
        todo.append(tuple(k if x == a else x for x in s))
    need(next(it, None) is None, "tree is used up")
    H = [[[3 * w[i] * w[i] if i == j else 4 * w[i] * w[j] + 2 * abs(w[i] * w[j]) for j in range(6)] for i in range(6)] for w in cuts]
    val = {}
    for q, (a, b, y, lam) in enumerate(C["duals"]):
        need(a <= b and len(y) == 6 and all(type(v) is int for v in y) and all(l >= 0 and type(l) is int for _, l in lam), "dual signs")
        if bad and q == 0:
            y = [y[0] + SC * D * D] + y[1:]
        u, v = V[a], V[b]
        e = 0
        for i in range(6):
            for j in range(i, 6):
                left = SC * (u[i] * v[j] + u[j] * v[i]) - 2 * sum(l * H[c][i][j] for c, l in lam)
                e = max(e, y[i] + y[j] - left)
        val[a, b] = 2 * sum(y) - 6 * e
    nrm = [sum(x * x for x in v) for v in V]
    least, cnt = None, 0
    for s in leaves:
        R = max(nrm[i] for i in s)
        for i, j in combinations_with_replacement(sorted(s), 2):
            dist = nrm[i] + nrm[j] - 2 * sum(x * y for x, y in zip(V[i], V[j]))
            num = 2000 * D * D * val[i, j] + 333 * 2 * SC * (nrm[i] * nrm[j] - R * dist)
            need(num > 0, "six-variable inequality")
            least = num if least is None else min(least, num)
            cnt += 1
    print(f"    cover: leaves={len(leaves)} pairs={len(val)} cuts={len(cuts)} checks={cnt} least margin={F(least, 4000 * SC * D ** 4)}")
    return cnt

GATES = [("plane", g1_plane), ("moments", g2_moment), ("rows", g3_rows), ("rank", g4_rank),
         ("axis", g5_axis), ("factor", g6_factor), ("blocks", g7_blocks),
         ("cover", cover_774)]

def self_scan():
    tree = ast.parse(open(os.path.abspath(__file__), encoding="utf-8").read())
    fl = sum(isinstance(x, ast.Constant) and type(x.value).__name__ in ("fl" + "oat", "comp" + "lex") for x in ast.walk(tree))
    fl += sum(isinstance(x, ast.Name) and x.id in ("fl" + "oat", "comp" + "lex") for x in ast.walk(tree))
    dv = sum(isinstance(x, (ast.Div,)) for x in ast.walk(tree))
    return fl, dv

def main():
    force = "--force-fail" in sys.argv[1:]
    t0 = time.time_ns()
    fl, dv = self_scan()
    bad, checks = 0, 0
    for name, g in GATES:
        try:
            c = g(force)
            checks += c
            print(f"  {name}: ok ({c})")
        except Reject as e:
            bad += 1
            print(f"  {name}: rejected ({e})")
    bad += int(fl > 0) + int(dv > 0)
    if force and bad != len(GATES):
        print("  a planted error was not noticed")
    code = 1 if (bad or force) else 0
    print(f"FloatOps={fl} AstDiv={dv} CHECKS={checks} BAD={bad} MS={(time.time_ns() - t0) // 10 ** 6} EXIT={code}")
    return code

if __name__ == "__main__":
    sys.exit(main())
