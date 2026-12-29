import ast, hashlib, math, random, sys

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

FAIL = '--force-fail' in sys.argv
F = math.factorial
C = math.comb

class Log:
    def __init__(self): self.n = 0; self.bad = []; self.out = []
    def ok(self, cond, tag):
        self.n += 1
        if not cond: self.bad.append(tag)

def cj(z): return (z[0], -z[1])
def mu(z, w): return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])
def ad(z, w): return (z[0]+w[0], z[1]+w[1])
def sc(t, z): return (t*z[0], t*z[1])
def n2(z): return z[0]*z[0]+z[1]*z[1]
def csum(it):
    a = b = 0
    for x, y in it: a += x; b += y
    return (a, b)

def ldl_sign(M):
    """(positive pivots, positive semidefinite?) of a symmetric rational matrix, exact elimination with integers"""
    L = 1
    for r in M:
        for x in r: L = L*Q(x).denominator//math.gcd(L, Q(x).denominator)
    A = [[int(x*L) for x in r] for r in M]; n = len(A); prev = 1; rank = 0
    for k in range(n):
        p = A[k][k]
        if p < 0: return rank, False
        if p == 0:
            if any(A[k][k:]): return rank, False
            continue
        rank += 1
        for i in range(k+1, n):
            f = A[k][i]
            for j in range(i, n):
                q, r = divmod(p*A[i][j]-f*A[k][j], prev); assert r == 0; A[i][j] = q
        prev = p
    return rank, True

def d2(f):
    """second derivative at 0 of a polynomial of degree at most 4, times 12"""
    return -f(2)+16*f(1)-30*f(0)+16*f(-1)-f(-2)

def s1():
    L = Log(); rng = random.Random(1)
    X, Y = range(2), range(3)
    g8 = [(0, 0)]*4+[(1, 0), (0, 1), (-1, 0), (0, -1)]
    pts = list(product(g8, repeat=2))
    for i, j, k, l in product(X, repeat=4):
        s = csum(mu(mu(p[i], p[j]), cj(mu(p[k], p[l]))) for p in pts)
        L.ok(s == (16*((i == k)*(j == l)+(i == l)*(j == k)), 0), 'moment')
    L.ok(csum(mu(mu(p[0], p[0]), mu(p[0], p[0])) for p in pts) == (32, 0), '(4,0) moment is not zero, never used')

    def rnd(): return (rng.randint(-4, 4), rng.randint(-4, 4))
    def herm():
        T = {}
        for a, b in product(X, repeat=2):
            for j, k in product(Y, repeat=2):
                if (b, a, k, j) in T: T[a, b, j, k] = cj(T[b, a, k, j])
                else: T[a, b, j, k] = (rng.randint(-4, 4), 0) if (a, j) == (b, k) else rnd()
        return T
    def quad():
        q = {}
        for a, b in product(X, repeat=2):
            for j, k in product(Y, repeat=2):
                q[a, b, j, k] = q.get((b, a, j, k)) or q.get((a, b, k, j)) or q.get((b, a, k, j)) or rnd()
        return q
    def Tv(T, x, y): return csum(mu(t, mu(mu(x[a], cj(x[b])), mu(cj(y[j]), y[k]))) for (a, b, j, k), t in T.items())
    def Qv(q, x, y): return csum(mu(t, mu(mu(x[a], x[b]), cj(mu(y[j], y[k])))) for (a, b, j, k), t in q.items())
    def nn(x): return sum(map(n2, x))
    def That(T, V): return csum(mu(t, mu(V[a][j], cj(V[b][k]))) for (a, b, j, k), t in T.items())
    def Dtr(T, V): return csum(mu(t, csum(mu(V[c][j], cj(V[c][k])) for c in X)) for (a, b, j, k), t in T.items() if a == b)
    def Qhat(q, V): return csum(mu(t, mu(V[a][j], V[b][k])) for (a, b, j, k), t in q.items())
    def star(V, g): return [csum(mu(cj(V[c][j]), g[c]) for c in X) for j in Y]
    for trial in range(6):
        T, q = herm(), quad(); V = [[rnd() for _ in Y] for _ in X]
        if FAIL and trial == 0: T[0, 0, 0, 0] = (T[0, 0, 0, 0][0], 1)
        fro = sum(n2(z) for r in V for z in r)
        e1 = sum(nn(p)*nn(star(V, p)) for p in pts)
        e2 = csum(Tv(T, p, star(V, p)) for p in pts); e3 = csum(Qv(q, p, star(V, p)) for p in pts)
        L.ok(e1 == 16*3*fro, 'E PR'); L.ok(e2 == sc(16, ad(Dtr(T, V), That(T, V))) and e2[1] == 0, 'E T')
        L.ok(e3 == sc(32, Qhat(q, V)), 'E Q')
        x, y = [rnd() for _ in X], [rnd() for _ in Y]
        xp = [sc(-1, cj(x[1])), cj(x[0])]; W = [[mu(x[a], cj(y[j])) for j in Y] for a in X]
        t, tp, qq = Tv(T, x, y)[0], Tv(T, xp, y)[0], Qv(q, x, y)[0]; P, R = nn(x), nn(y)
        L.ok(Dtr(T, W) == (t+tp, 0) and That(T, W) == (t, 0) and Qhat(q, W)[0] == qq, 'D(xy*) = T + T_perp')
        A = 6*P*R+Dtr(T, W)[0]+That(T, W)[0]+6*Qhat(q, W)[0]
        L.ok(A+(6*P*R-tp)+4*t+6*(P-R)**2 == 6*(P*P+R*R+t+qq), '6F identity')
        def Fv(a, b): return nn(a)**2+nn(b)**2+Tv(T, a, b)[0]+Qv(q, a, b)[0]
        L.ok(d2(lambda s: Fv([sc(s, z) for z in x], y)) == 24*(t+qq), 'axis Hessian')
        L.ok(d2(lambda s: Fv([sc(1+s, z) for z in x], [sc(1-s, z) for z in y])) == 24*(6*P*P+6*R*R-2*t-2*qq), 'opposite Hessian')
        L.ok(d2(lambda s: Fv([mu((1, s), z) for z in x], [mu((1, -s), z) for z in y])) == 24*(2*P*P+2*R*R+2*t-6*qq), 'imaginary Hessian')
    L.ok(all(6*P*P == 6*(P-0)**2 for P in range(9)), 'M1')
    for P, R, t, z in product(range(4), range(4), range(-2, 9), range(0, 5)):
        if t >= z and t+z <= 6*P*R and 3*z <= 2*P*R+t:
            L.ok(t+z <= 6*(P+1)*(R+1) and 3*z <= 2*(P+1)*(R+1)+t, 'degenerate monotone')
    L.out.append('64 points, 16 moments, 6 random (T,Q,V), identity 6F, three Hessians')
    return L

def star_forms(P2, R2, PR4, ph):
    """2W and 2Phi of P2*P^2 + R2*R^2 + 4*PR4*PR - ph*Re((x.x)conj(y.y)) on C^2+C^3, as functions of indices"""
    b = lambda i: i >= 2
    def W2(i, j, k, l):
        v = 0
        if b(i) == b(j) == b(k) == b(l): v = (R2 if b(i) else P2)*((i == k)*(j == l)+(i == l)*(j == k))
        elif b(i) != b(j) and b(k) != b(l): v = 2*PR4*((i == k)*(j == l)+(i == l)*(j == k))
        if i == j and k == l and b(i) != b(k): v -= ph
        return v
    return W2

def s2():
    L = Log(); rng = random.Random(2)
    ks = {(p, q): Q(9*p*q, (p+1)*(q+1)) for p in range(1, 5) for q in range(1, 6-p)}
    L.ok(max(ks.values()) == Q(9, 2) == ks[2, 3] and ks[2, 2] == 4 and Q(9, 2) < Q(17, 8)**2, 'k table')
    d = (Q(17, 8)-1)*Q(8, 25)
    L.ok(d == Q(9, 25) and d-(1+d)*Q(1, 5) == Q(11, 125 if not FAIL else 124), '11/125')
    cases = []
    for _ in range(60):
        hs = [[rng.randint(0, 5) for _ in range(5)] for _ in range(rng.randint(1, 4))]
        cases.append([[Q(sum(h[a]*h[c] for h in hs), 1 if a == c else 2) for c in range(5)] for a in range(5)])
    ext = [[Q(1) if a == c else Q(1, 2) if (a < 2) == (c < 2) else Q(3, 2) for c in range(5)] for a in range(5)]
    for no, M in enumerate(cases+[ext]):
        for p in (1, 2, 3, 4):
            q = 5-p
            for _ in range(3):
                u = [rng.randint(0, 4) for _ in range(p)]+[0]*q; v = [0]*p+[rng.randint(0, 4) for _ in range(q)]
                if no == len(cases): u = [1]*p+[0]*q; v = [0]*p+[1]*q
                m = lambda s, t: sum(M[a][c]*s[a]*t[c] for a in range(5) for c in range(5))
                D, E = sum(M[a][a]*u[a]**2 for a in range(5)), sum(M[a][a]*v[a]**2 for a in range(5))
                A, B, Z = m(u, u), m(v, v), m(u, v)
                L.ok(4*Z*Z <= 9*min(2*A-D, p*D)*min(2*B-E, q*E), 'planes')
                L.ok(Z*Z <= ks[p, q]*A*B, 'k bound')
                L.ok((p+1)*min(2*A-D, p*D) <= 2*p*A, 'min bound')
    u, v = [1, 1, 0, 0, 0], [0, 0, 1, 1, 1]
    m = lambda s, t: sum(ext[a][c]*s[a]*t[c] for a in range(5) for c in range(5))
    L.ok(m(u, v)**2 == ks[2, 3]*m(u, u)*m(v, v), 'k(2,3) attained by P^2+6PR+R^2')
    for (p, q), (k, w11, w12, w21) in {(2, 3): (Q(17, 16), Q(5, 12), Q(1, 4), Q(1, 3)), (1, 4): (Q(17, 12), Q(3, 10), Q(1, 5), Q(1, 2))}.items():
        ik = Q(k.denominator, k.numerator)
        L.ok(w11+w12+w21 == 1 and p*w21 <= w11+w12 and q*w12 <= w11+w21 and 3*k*(w11+w12) <= Q(17, 8) and 3*ik*(w11+w21) <= Q(17, 8), 'weights')
    W2 = star_forms(169, 256, Q(517, 2), 208); I = range(5)
    L.ok(all(sum(W2(i, j, k, j) for j in I) == 2*1029*(i == k) for i, k in product(I, repeat=2)), 'balanced, r=1029')
    sym = [((i, j, 1), (j, i, 1)) if i != j else ((i, i, 1),) for i, j in combinations_with_replacement(I, 2)]
    ant = [((i, j, 1), (j, i, -1)) for i, j in combinations(I, 2)]
    def gram(basis, W2, al, de, et):
        return [[sum(s*t*(al*W2(i, l, k, j)+2*de*(i == k)*(j == l)+2*et*(i == j)*(k == l)) for i, j, s in e for k, l, t in f) for f in basis] for e in basis]
    r = 1029; dd = Q(9, 25)*r; ee = -Q(34, 125)*r
    L.ok(ldl_sign(gram(sym, W2, 1, dd, ee))[1] and ldl_sign(gram(ant, W2, 1, dd, 0))[1], 'Gram with 9/25')
    L.ok(not ldl_sign(gram(sym, W2, 1, Q(r, 4), -Q(r, 4)))[1], 'the constant 1/4 fails')
    def f(z):
        w = [ad(z[1], mu((0, -1), z[0])), z[2], ad(z[3], sc(-1, z[0])), z[4]]
        a = sum(map(n2, w)); b = csum(mu(x, x) for x in w)
        return 4*a*a-n2(b)
    z0 = [(1, 0), (0, 1), (0, 0), (1, 0), (0, 0)]
    for _ in range(20):
        z = [(rng.randint(-5, 5), rng.randint(-5, 5)) for _ in I]; w = (rng.randint(-5, 5), rng.randint(-5, 5))
        L.ok(f([ad(a, mu(w, b)) for a, b in zip(z, z0)]) == f(z), 'C1 translation')
    L.ok(f(z0) == 0 and (0**4, (-1)**4) == (0, 1), 'guard M2: (Re z)^4 vanishes at i, not at i*i')
    L.out.append('k(2,3)^2=9/2, 61 forms x 4 inertias, Gram 15+10 exact, C1')
    return L

class K:
    """a + b sqrt(89)"""
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = Q(a); s.b = Q(b)
    def __add__(s, o): o = kk(o); return K(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return K(-s.a, -s.b)
    def __sub__(s, o): return s+(-kk(o))
    def __rsub__(s, o): return kk(o)-s
    def __mul__(s, o): o = kk(o); return K(s.a*o.a+89*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__ = __mul__
    def inv(s): n = s.a*s.a-89*s.b*s.b; i = Q(n.denominator, n.numerator); return K(s.a*i, -s.b*i)
    def sgn(s):
        x, y = (s.a > 0)-(s.a < 0), (s.b > 0)-(s.b < 0)
        if x*y >= 0: return x or y
        c = s.a*s.a-89*s.b*s.b; return x*((c > 0)-(c < 0))
    def __eq__(s, o): o = kk(o); return s.a == o.a and s.b == o.b
def kk(x): return x if isinstance(x, K) else K(x)

def psdK(M):
    A = [[kk(x) for x in r] for r in M]; n = len(A); rank = 0
    for k in range(n):
        s = A[k][k].sgn()
        if s < 0: return rank, False
        if s == 0:
            if any(x.sgn() for x in A[k][k:]): return rank, False
            continue
        rank += 1; iv = A[k][k].inv()
        for i in range(k+1, n):
            if A[k][i].sgn():
                f = A[k][i]*iv
                for j in range(i, n): A[i][j] = A[i][j]-f*A[k][j]
    return rank, True

def s3():
    L = Log(); I = range(5)
    s = K(Q(3, 10), Q(1, 10)); s2_ = s*s
    L.ok((5*s2_-3*s-4) == 0, 'root')
    c = 8*s-6*s.inv(); r = 6*s2_-3; tau = 2*s2_-3; d = 6-c
    L.ok((c-4).sgn() > 0 and (6-c).sgn() > 0 and (c-d).sgn() >= 0 and (2+c-3*d).sgn() > 0, 'convex window 4<c<6 at s*')
    ratio = tau*r.inv()
    L.ok(ratio == K(Q(19, 9), Q(-2, 9)) and (ratio-Q(14670, 10**6)).sgn() > 0 and (Q(14671, 10**6)-ratio).sgn() > 0, 'ratio')
    if FAIL: d = d+Q(1, 1000)
    W2 = star_forms(1, s2_, c*s*Q(1, 4), s*d)
    L.ok(all(sum((kk(W2(i, j, k, j)) for j in I), K(0)) == 2*r*(i == k) for i, k in product(I, repeat=2)), 'balanced')
    sym = [((i, j, 1), (j, i, 1)) if i != j else ((i, i, 1),) for i, j in combinations_with_replacement(I, 2)]
    ant = [((i, j, 1), (j, i, -1)) for i, j in combinations(I, 2)]
    def Phi(basis, al, de, et): return [[sum((kk(q1*q2)*(al*W2(i, l, k, j)+2*de*(i == k)*(j == l)+2*et*(i == j)*(k == l)) for i, j, q1 in e for k, l, q2 in f), K(0)) for f in basis] for e in basis]
    def Wg(t): return [[sum((kk(q1*q2)*(W2(i, j, k, l)+2*t*(i == k)*(j == l)) for i, j, q1 in e for k, l, q2 in f), K(0)) for f in sym] for e in sym]
    b = r-5*(2*s2_-Q(3, 2))
    G1, G2 = Phi(sym, 1, tau-(b+tau), b+tau), Phi(ant, 1, tau-(b+tau), 0)
    R1, R2, R3 = psdK(G1), psdK(G2), psdK(Wg(tau))
    L.ok(R1[1] and R2[1] and R1[0] < 15, 'alpha=0 block is PSD and singular at tau')
    L.ok(R3[1] and R3[0] < 15, 'alpha=1 block is PSD and singular at tau')
    X = [[K(0)]*5 for _ in I]
    x1 = K(1); x2 = (1+tau)*Q(2, 3)*(s*d).inv() if not FAIL else K(1)
    for i in I: X[i][i] = x1 if i < 2 else x2
    WX = sum((X[i][i]*X[k][k]*W2(i, i, k, k) for i in I for k in I), K(0)); NX = sum((X[i][i]*X[i][i] for i in I), K(0))
    L.ok(WX+2*tau*NX == 0, 'test vector value -tau')
    y = [3, 3, -2, -2, -2]
    PY = sum((kk(y[i]*y[k])*W2(i, k, k, i) for i in I for k in I), K(0)); PI = sum((kk(W2(i, k, k, i)) for i in I for k in I), K(0))
    L.ok(PY == 2*30*b and PI == 2*5*r and 4*b+r+5*tau == 0, 'values b0 and r')
    for al, de, et in product((-3, 0, 2), (-1, 4), (-5, 7)):
        t = 11; a_, b_, c_ = 13, -17, 19
        L.ok(5*(al*a_+t+de)+4*((1-al)*b_-de-et)+((1-al)*c_-de+4*et) == 5*(t+al*a_)+(1-al)*(4*b_+c_), 'Farkas')
    for z in range(-4, 5):
        h = 6*z-8*z*z+6
        L.ok(2*((2*z*z-2)*(3*z*z-3))-3*h*h == -12*(5*z*z-3*z-4)*(3*z*z-3*z-2) and h*h-4*(z*z-1)**2 == 4*(5*z*z-3*z-4)*(3*z*z-3*z-2), 'crossing')
    L.ok(6*6 > 33 and Q(51-6, 6) > 6, 'c(s2) = (51-sqrt33)/6 > 6')
    for n in range(1160, 1318, 6):
        z = Q(n, 1000); h = 6*z-8*z*z+6; rr = 6*z*z-3
        u0 = (kk(2*z*z-3)-ratio*rr).sgn() <= 0
        m11, m22 = 1+ratio*rr, z*z+ratio*rr
        u1 = (m11*m22-Q(3, 2)*h*h).sgn() >= 0 and m11.sgn() > 0
        L.ok(u0 or u1, 'grid')
    L.out.append('tau/r = (19-2 sqrt 89)/9 : 15+10+15 dimensional forms exact in Q(sqrt 89)')
    return L

def pfF(n, a, b, X):
    M = [[sum(X[w][i]*X[w][j] for w in range(n)) for j in range(n)] for i in range(n)]
    t = sum(M[i][j]**2 for i in range(n) for j in range(n))
    return Q(a*t, 2)+sum(v*(X[i][j]*X[k][l]-X[i][k]*X[j][l]+X[i][l]*X[j][k])**2 for (i, j, k, l), v in b.items())

def skew(n, e):
    X = [[Q(0)]*n for _ in range(n)]
    for (i, j), v in e.items(): X[i][j] += v; X[j][i] -= v
    return X

def s4():
    L = Log(); rng = random.Random(3)
    for n in (4, 5, 6, 7):
        I4 = list(combinations(range(n), 4)); b = {I: rng.randint(-9, 20) for I in I4}; a = 3
        for (i, j, k, l) in I4:
            p, q = rng.randint(1, 5), rng.randint(1, 5)
            L.ok(pfF(n, a, b, skew(n, {(i, j): p, (k, l): q})) == a*(p**4+q**4)+b[i, j, k, l]*p*p*q*q+(FAIL and n == 4), 'two edges')
            f1 = d2(lambda t: pfF(n, a, {(i, j, k, l): b[i, j, k, l]}, skew(n, {(i, j): 1, (k, l): t})))
            f2 = d2(lambda t: pfF(n, a, {(i, j, k, l): b[i, j, k, l]}, skew(n, {(i, j): 1+t, (k, l): 1-t})))
            L.ok(f1 == 24*b[i, j, k, l] and f2 == 48*(6*a-b[i, j, k, l]), 'two facets')
    b = {I: (6 if I == (0, 1, 2, 3) else 0) for I in combinations(range(5), 4)}
    X0 = {(0, 1): 2, (2, 3): 2, (0, 4): 1}; D = {(0, 1): 2, (2, 3): -2, (0, 4): -1}
    g = lambda t: pfF(5, 1, b, skew(5, {e: X0[e]+t*D[e] for e in X0}))
    L.ok(d2(g) == 48*(-5) and g(Q(1, 4))+g(-Q(1, 4)) < 2*g(0), 'n=5 box is not sufficient, -5')
    X1 = {(0, 1): 1, (2, 3): 2, (2, 4): 2}; D1 = {(0, 2): 1, (0, 3): 1, (0, 4): -1, (1, 3): 2, (1, 4): -2}
    L.ok(d2(lambda t: pfF(5, 1, b, skew(5, {**X1, **{e: t*v for e, v in D1.items()}}))) == 48*(-5), 'second witness (R3B)')
    L.out.append('n=4..7 all blocks, two facets, two witnesses of -5')
    return L

GS = {(1, 1), (0, 4), (4, 0), (1, 5), (5, 1), (5, 5)}
def G(i, j): return int((i, j) in GS)

def rank_mod(M, p):
    A = [r[:] for r in M]; r = 0
    for c in range(len(A[0])):
        s = next((i for i in range(r, len(A)) if A[i][c] % p), None)
        if s is None: continue
        A[r], A[s] = A[s], A[r]; iv = pow(A[r][c], -1, p)
        for i in range(r+1, len(A)):
            if A[i][c] % p:
                f = A[i][c]*iv % p; A[i] = [(x-f*y) % p for x, y in zip(A[i], A[r])]
        r += 1
    return r

def pt_blocks(num, den):
    """partial transpose of den*S(num/den) split by the swap into 21 + 15 dimensional real blocks"""
    def s(i, j, k, l): return (den*46*F(i+j)*F(10-i-j) if i+j == k+l else 0)+28800*num*G(i, j)*G(k, l)
    P = [(i, j) for i in range(6) for j in range(i, 6)]; N = [(i, j) for i, j in P if i < j]
    pt = lambda a, b: s(a[0], b[1], b[0], a[1])
    sw = lambda a: (a[1], a[0])
    B1 = [[pt(a, b)+pt(a, sw(b))+pt(sw(a), b)+pt(sw(a), sw(b)) for b in P] for a in P]
    B2 = [[pt(a, b)-pt(a, sw(b))-pt(sw(a), b)+pt(sw(a), sw(b)) for b in N] for a in N]
    return B1, B2

def s5():
    L = Log(); rng = random.Random(4); I = range(6)
    text = '\n'.join(' '.join(str((46*F(i+j)*F(10-i-j) if i+j == k+l else 0)+28800*G(i, j)*G(k, l)) for k in I for l in I) for i in I for j in I)+'\n'
    L.ok(hashlib.sha256(text.encode()).hexdigest() == '1a8ce1fefc07006935732adabead0bc036d3da6bf9b51a8d89d97f127a310cac', 'S(1) integer matrix digest')
    L.ok(text.encode() == Path(__file__).resolve().parent.parent.joinpath('symmetric6.txt').read_bytes(), 'matrix replay')
    L.ok(46*F(11) >= (32 + int(FAIL))*28800*1944, 'pairing through 32')
    dl = lambda M: [[M[i][j+1]-M[i+1][j] for j in range(5)] for i in range(5)]
    g6 = [[G(i, j) for j in I] for i in I]; D = dl(g6)
    L.ok(D == [[0, -1, 0, 1, 0], [1, 0, 0, 0, 1], [0]*5, [-1, 0, 0, 0, 0], [0, -1, 0, 0, 0]], 'displacement')
    pf = D[0][1]*D[3][4]-D[0][3]*D[1][4]+D[0][4]*D[1][3]
    L.ok(pf == -1, 'Pf = -1, so rank 4 and image {w2 = 0}')
    det3 = lambda m: m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
    for x, y in product(range(-3, 4), repeat=2): L.ok(det3([[1, 0, x], [0, 0, 1], [x, 1, y]]) == -1+(FAIL and x == 0), 'rank obstruction')
    for h0, h1, h9, h10 in product(range(-2, 3), repeat=4):
        M = [[h0, h1, 1, 0], [h1, 1, 0, 1], [1, 0, 0, h9], [0, 1, h9, 1+h10]]
        L.ok(det3([[M[a][c] for c in (1, 2, 3)] for a in (0, 1, 2)]) == -h9, 'minor 1')
        L.ok(det3([[M[a][c] for c in (0, 1, 2)] for a in (0, 2, 3)]) == 1-h1*h9, 'minor 2')
    nodes = [((1, 0), Q(1289426575, 36)), ((1, 1), Q(71019998, 375)), ((2, 1), Q(449443, 24696)), ((3, 1), Q(160126, 14567553)),
             ((3, 2), Q(2269571, 1120581000)), ((4, 1), Q(146303, 2427925500))]
    for s in range(11):
        L.ok(sum(w*(a**(2*(10-s))*b**(2*s)+b**(2*(10-s))*a**(2*s)) for (a, b), w in nodes) == 46*F(s)*F(10-s), 'quadrature')
        L.ok(all((s+10*t) % 11 != 0 for t in range(11) if t != s), 'phases')
    for num, want in ((5389329, True), (5389331, False)):
        r = [ldl_sign(B) for B in pt_blocks(num, 10**6)]
        L.ok((r[0] == (21, True) and r[1] == (15, True)) == want, 'PPT bracket')
    L.ok(sum(C(5, i)*C(5, j)*G(i, j) for i in I for j in I) == 46 and 11*C(10, 5) == 2772 and 2*F(5)**2*1386 == F(11), 'norm 46, 11!=2(5!)^2 1386')
    L.ok(Q(1386, 144) == Q(77, 8) and 5389331*8 < 77*10**6, '77/8 above the PPT end')
    for x in range(-6, 12): L.ok((1+2*x)**3-27*x*x == (x-1)**2*(8*x+1), 'Jensen weight')
    for e in range(-5, 6):
        ix = [(i, i-e) for i in I if 0 <= i-e < 6]
        H = [[F(i+l)*F(10-i-l)-(F(i)*F(5-i)*F(j)*F(5-j) if i == k else 0) for k, l in ix] for i, j in ix]
        L.ok(ldl_sign(H)[1], 'B^Gamma >= C')
    def pair(As, t):
        tot = Q(0)
        for A in As:
            AS = csum(mu(mu(A[i][k], A[j][l]), ((46*F(i+j)*F(10-i-j) if i+j == k+l else 0), 0)) for i, j, k, l in product(I, repeat=4))
            GG = csum(mu(A[i][k], A[j][l]) for (i, j) in GS for (k, l) in GS)
            tot += AS[0]+28800*t*GG[0]
        return tot
    for _ in range(6):
        As = []
        for _k in range(2):
            B = [[(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in I] for _ in range(2)]
            As.append([[csum(mu(cj(B[r][i]), B[r][k]) for r in range(2)) for k in I] for i in I])
        L.ok(pair(As, Q(77, 8)) >= 0, 'barrier sample')
    L.out.append('S(1) hash match, PPT bracket 5389329..5389331, pairing through 32')
    return L

def s6():
    L = Log(); rng = random.Random(5)
    p, r, q, s, X, Y = 1, 1, 1, 2, 1, 0
    pure = p*p*r*r*(1+2*X*X)+q*q*s*s*(1+2*Y*Y)
    L.ok(pure == 7 and (2+2*X*X+2*Y*Y)*p*q*r*s == 8 and pure < 8, 'stronger lower bound is false')
    x, a, y, b = (1, 0), (1, 0), (1, 0), (0, 2)
    f = lambda t: sum((u+t*v)**2 for u, v in zip(x, a))**2+sum((u+t*v)**2 for u, v in zip(y, b))**2
    L.ok(d2(f) == 48*7, 'the same number from the form itself')
    for _ in range(400):
        p, q, r, s = (rng.randint(1, 9) for _ in range(4)); m = rng.randint(1, 9); X, Y = Q(rng.randint(-m, m), m), Q(rng.randint(-m, m), m)
        L.ok(p*p*r*r*(1+2*X*X)+q*q*s*s*(1+2*Y*Y) >= (2+4*abs(X*Y))*p*q*r*s, 'repaired pure bound')
        l = Q(rng.randint(0, 30), 5); u = l+Q(rng.randint(0, 30), 5)
        L.ok(2+4*abs(X*Y)+l*(1-2*X*Y)-(u-l) >= (2+2*l-u)*(1-abs(X*Y))+(6-u)*abs(X*Y)+(1 if FAIL else 0), 'final bound')
    def g(c, z, w):
        P, R = sum(map(n2, z)), sum(map(n2, w)); e = mu(csum(mu(t, t) for t in z), cj(csum(mu(t, t) for t in w)))[0]
        return P*P+R*R+c*P*R-(6-c)*e
    for _ in range(300):
        z, w, a, b = ([(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in range(k)] for k in (2, 3, 2, 3))
        for c in (4, 6):
            L.ok(d2(lambda t: g(c, [ad(u, sc(t, v)) for u, v in zip(z, a)], [ad(u, sc(t, v)) for u, v in zip(w, b)])) >= 0, 'window Hessian')
    z, w, a, b = [(1, 0), (0, 0)], [(0, 1), (0, 0), (0, 0)], [(0, 1), (0, 0)], [(1, 0), (0, 0), (0, 0)]
    L.ok(d2(lambda t: g(Q(39, 10), [ad(u, sc(t, v)) for u, v in zip(z, a)], [ad(u, sc(t, v)) for u, v in zip(w, b)])) < 0, 'c < 4 is not convex')
    for _ in range(50):
        z, w = [(rng.randint(-5, 5), rng.randint(-5, 5)) for _ in range(2)], [(rng.randint(-5, 5), rng.randint(-5, 5)) for _ in range(3)]
        P, R = sum(map(n2, z)), sum(map(n2, w)); e = mu(csum(mu(t, t) for t in z), cj(csum(mu(t, t) for t in w)))[0]
        L.ok(P*R-e == 2*sum(mu(t, cj(v))[1]**2 for t in z for v in w), 'PR - Re = 2 sum Im^2')
    L.out.append('7 < 8 rules out the stronger bound, 2+4|XY| repairs it')
    return L

SECTIONS = {'S1': s1, 'S2': s2, 'S3': s3, 'S4': s4, 'S5': s5, 'S6': s6}

def hygiene():
    t = ast.parse(Path(__file__).read_text(encoding='utf-8')); fl = dv = 0
    for n in ast.walk(t):
        fl += isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
        fl += isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ('float', 'complex')
        dv += isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, ast.Div)
    return fl, dv

def run(name):
    L = SECTIONS[name](); return name, L.n, L.bad, L.out

if __name__ == '__main__':
    only = sys.argv[sys.argv.index('--only')+1].split(',') if '--only' in sys.argv else list(SECTIONS)
    fl, dv = hygiene(); bad = fl+dv; total = 0; hit = 0
    if only:
        for name, n, b, out in map(run, only):
            total += n; bad += len(b); hit += bool(b)
            print(name, 'checks', n, 'BAD', len(b), sorted(set(b))[:6], '|', '; '.join(out))
    code = int(bad > 0)
    if FAIL: print('planted errors detected in', hit, 'of', len(only), 'sections')
    print(f'FloatOps={fl} AstDiv={dv} CHECKS={total} BAD={bad} EXIT={code}')
    sys.exit(code)
