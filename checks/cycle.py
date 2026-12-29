import ast, itertools, sys, time
from fractions import Fraction as Fr
from math import gcd, isqrt
FF = '--force-fail' in sys.argv; T0 = time.monotonic_ns(); SEC = {}; cur = ['']
def sec(n): cur[0] = n; SEC.setdefault(n, [0, 0])
def ck(c, msg=''):
    SEC[cur[0]][0] += 1
    if not c:
        SEC[cur[0]][1] += 1
        if SEC[cur[0]][1] <= 2: print('  BAD', cur[0], msg)
bad = lambda x, y: y if FF else x
src = ast.parse(open(__file__, encoding='utf-8').read())
FLO = sum(isinstance(n, ast.Constant) and type(n.value).__name__ in ('float', 'complex') or isinstance(n, ast.Name) and n.id in ('float', 'complex') for n in ast.walk(src))
DIV = sum(isinstance(n, ast.Div) for n in ast.walk(src))

class G:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = a; s.b = b
    def __add__(s, o): return G(s.a+o.a, s.b+o.b)
    def __sub__(s, o): return G(s.a-o.a, s.b-o.b)
    def __mul__(s, o): return G(s.a*o.a-s.b*o.b, s.a*o.b+s.b*o.a)
    def c(s): return G(s.a, -s.b)
    def n(s): return s.a*s.a+s.b*s.b
gv = lambda *xs: [x if isinstance(x, G) else G(*x) if isinstance(x, tuple) else G(x) for x in xs]
def F5(z, m=5):
    q = [x.n() for x in z]; r = [x*x for x in z]
    return [sum(x*x for x in q)] + [2*sum(q[i]*q[(i+s) % m] for i in range(m)) for s in (1, 2)] + [2*sum((r[i].c()*r[(i+s) % m]).a for i in range(m)) for s in (1, 2)]
def t2(Fn, z, w):
    p = Fn([a+b for a, b in zip(z, w)]); m = Fn([a-b for a, b in zip(z, w)]); a = Fn(z); b = Fn(w)
    return [Fr(x+y-2*u-2*v, 2) for x, y, u, v in zip(p, m, a, b)]
def isq(n, k=30): return isqrt(n*10**(2*k))
class S5:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = o if isinstance(o, S5) else S5(o); return S5(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return S5(-s.a, -s.b)
    def __sub__(s, o): return s+(-(o if isinstance(o, S5) else S5(o)))
    def __mul__(s, o): o = o if isinstance(o, S5) else S5(o); return S5(s.a*o.a+5*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__ = __mul__
    def inv(s): d = s.a*s.a-5*s.b*s.b; return S5(Fr(s.a.numerator, s.a.denominator)*Fr(d.denominator, d.numerator), -s.b*Fr(d.denominator, d.numerator))
    def sg(s):
        a, b = s.a, s.b; x = (a > 0)-(a < 0); y = (b > 0)-(b < 0)
        if x*y >= 0: return x or y
        return x if a*a > 5*b*b else (y if a*a < 5*b*b else 0)
    def __eq__(s, o): o = o if isinstance(o, S5) else S5(o); return s.a == o.a and s.b == o.b
r5 = S5(0, 1)
def ldl(M):
    M = [r[:] for r in M]; n = len(M); rk = 0
    for c in range(n):
        d = M[c][c]
        if d < 0: return False, rk
        if d == 0:
            if any(M[c][q] != 0 for q in range(c, n)): return False, rk
            continue
        rk += 1
        for r in range(c+1, n):
            if M[r][c]:
                f = M[r][c]*Fr(d.denominator, d.numerator)
                for q in range(c, n): M[r][q] -= f*M[c][q]
    return True, rk
dec = lambda x, k=10: (x.numerator*10**k)//x.denominator

sec('T1-1')
Qz = lambda m, R: 2*(7*m-9)*R*R-(m-1)*(9*m*m-5*m+bad(18, 19))*R+8*m*(m-1)**2
for m in range(2, 26):
    E = [Fr(1)]
    for k in range(1, 5): E.append(E[-1]*Fr(k, m+k-1))
    p2 = [2, -4*(m+1), (m+1)*(m+2)]
    ck(sum(p2[k]*E[k] for k in range(3)) == 0 and sum(p2[k]*E[k+1] for k in range(3)) == 0, 'orth')
    ck(sum(p2[i]*p2[j]*E[i+j] for i in range(3) for j in range(3)) == Fr(4*(m-1), m+3))
    ck((sum(p2), 2*2-4*(m+1), 2) == (m*(m-1), -4*m, 2))
    for R in (Fr(-3), Fr(-1, 2), Fr(0), Fr(1, 3), Fr(1), Fr(2)):
        s = R*Fr(1, m*(m-1)); A = 1-m*(m-1)*s; B = 1+2*m*s; C = 1-2*s
        ck(m*(m-1)**2*(9*A*C-B*B) == Qz(m, R), 'quad')
    ck(Qz(m, 0) > 0 and Qz(m, 1) == -m*(m+1)**2)
    ck(81*Qz(m, Fr(8, 9)) == -16*(18*m*m+7*m-9))
    ck(Qz(m, Fr(8, 9)-Fr(1, m)) > 0, 'limit')
nd = [m*m*Qz(m, Fr(8, 9)-Fr(1, m)) for m in range(2, 15)]; ck(all(type(x) is Fr for x in nd)); newt = []
while nd: newt.append(nd[0]); nd = [b-a for a, b in zip(nd, nd[1:])]
ck(newt[0] > 0 and all(x >= 0 for x in newt) and all(x == 0 for x in newt[6:]), ('newton', newt[:7]))
for R in range(-3, 5): ck(Qz(2, R) == 2*(2-5*R)*(4-R) and Qz(5, R) == 4*(13*R-10)*(R-16))
import random; rnd = random.Random(46)
for m in (2, 3, 4, 5):
    for _ in range(12):
        z = [rnd.randint(-6, 6) for _ in range(2*m)]; d = [rnd.randint(-6, 6) for _ in range(2*m)]
        u, v, du, dv = z[:2], z[2:], d[:2], d[2:]; dot = lambda a, b: sum(x*y for x, y in zip(a, b))
        f = lambda x: (dot(x[:2], x[:2])**2, 2*dot(x[:2], x[:2])*dot(x[2:], x[2:]), dot(x[2:], x[2:])**2)
        P = f([a+b for a, b in zip(z, d)]); M = f([a-b for a, b in zip(z, d)]); a = f(z); b = f(d); L = [Fr(P[i]+M[i]-2*a[i]-2*b[i], 4) for i in range(3)]
        w = lambda x, y: dot(x, x)*dot(y, y)-dot(x, y)**2; pu, qv = dot(u, du), dot(v, dv); cross = sum((v[a_]*du[i]+u[i]*dv[a_])**2 for i in range(2) for a_ in range(2*m-2))
        ck(L == [w(u, du)+3*pu*pu, cross+2*pu*qv, w(v, dv)+3*qv*qv], 'hess')
u, v = [3, 1], [2, 5, 1, 0]; ck(all(v[a_]*u[i]-u[i]*v[a_] == 0 for i in range(2) for a_ in range(4)))

sec('T1-2')
def polymul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return r
def mats(n):
    mom = [Fr(1)]
    for k in range(1, 8): mom.append(mom[-1]*Fr(2*k-1, n+2*k-2))
    Ex = lambda p: sum(c*mom[i//2] for i, c in enumerate(p) if i % 2 == 0)
    def add(*ps): L = max(map(len, ps)); return [sum((p[i] for p in ps if i < len(p)), Fr(0)) for i in range(L)]
    sc = lambda c, p: [c*x for x in p]
    basis = []
    for a1, a2, b in ((1, 0, 0), (0, 1, 0), (0, 0, 1)): basis.append(([Fr(a2), Fr(0), Fr(a1-a2-b)], [Fr(0), Fr(b)]))
    u = [Fr(0), Fr(1)]; M0 = [[None]*3 for _ in range(3)]; M4 = [[None]*3 for _ in range(3)]
    for i, (al, be) in enumerate(basis):
        for j, (ga, de) in enumerate(basis):
            wV, wW = add(al, polymul(be, u)), add(ga, polymul(de, u)); V1, W1 = add(polymul(al, u), be), add(polymul(ga, u), de)
            VW = add(polymul(al, ga), polymul(polymul(al, de), u), polymul(polymul(be, ga), u), polymul(be, de))
            d4 = add(sc(4, VW), sc(8, polymul(wV, wW)))
            dq = sc(12, polymul(polymul(u, u), polymul(V1, W1)))
            dm = add(sc(2, polymul(V1, W1)), sc(4, polymul(u, add(polymul(V1, wW), polymul(W1, wV)))), sc(2, polymul(polymul(u, u), VW)))
            M0[i][j] = Ex(d4); h = add(sc(Fr((n+2)*(n+4)), dq), sc(Fr(-6*(n+2)), dm), sc(Fr(3), d4)); M4[i][j] = Ex(h)*Fr(1, n*n-1)
    return M0, M4
det3 = lambda M: M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
for n in range(2, 41):
    q5 = n**5+12*n**4+37*n**3-18*n*n-bad(128, 127)*n+96; ck(q5 == (n-1)**2*(n+4)**2*(n+6), 'quintic')
    M0, M4 = mats(n); a, b_, c_ = q5, 6*n*(n-1)*(n+4)*(n+6), 18*n*(n-2); base = None
    for lam in (Fr(1), Fr(2), Fr(-1), Fr(1, 3)):
        d = det3([[M4[i][j]-lam*M0[i][j] for j in range(3)] for i in range(3)]); g = lam*(a*lam*lam-b_*lam+c_)
        if g != 0: base = d*Fr(g.denominator, g.numerator) if base is None else base; ck(d == base*g and base != 0, 'char')
        else: ck(d == 0)
    ck(all(M0[i][j]*n*(n+2) == [[36, 12*(n-1), 0], [12*(n-1), 12*(n*n-1), 0], [0, 0, 4*(n-1)]][i][j] for i in range(3) for j in range(3)))
    ck(b_*b_-4*a*c_ == 36*n*(n+6)*(n+2)**2*(n-1)**2*(n+4)**2, 'disc')
    gap = (n-2)**2*(n+6)-9*n; ck(gap == (n-4)*(n*n+6*n-5)+4 and (gap > 0) == (n >= 4), 'phase')
    ck((n*n+3*n-4)-3*n == (n-2)*(n+2))
for n, (p, q, r, d) in {2: (2, 0, 1, 5), 3: (9, 5, 3, 14), 4: (10, 3, 10, 20), 5: (55, 7, 55, 132)}.items():
    a, b_, c_ = (n-1)**2*(n+4)**2*(n+6), 6*n*(n-1)*(n+4)*(n+6), 18*n*(n-2)
    ck(a*(p*p+q*q*r)-b_*p*d+c_*d*d == 0 and 2*a*p*q-b_*q*d == 0) if n > 2 else ck(a*4-b_*2+c_ == 0)

def blank(m=5): return [[Fr(0)]*(m*m) for _ in range(m*m)]
def Md(m=5):
    M = blank(m)
    for i in range(m): M[i*m+i][i*m+i] += 1
    return M
def Mh(s, m=5):
    M = blank(m)
    for i in range(m):
        j = (i+s) % m
        for a in (i*m+j, j*m+i):
            for b in (i*m+j, j*m+i): M[a][b] += Fr(1, 2)
        M[i*m+i][j*m+j] += Fr(1, 2); M[j*m+j][i*m+i] += Fr(1, 2)
    return M
def T3(s, m=5):
    M = blank(m)
    for i in range(m):
        a, b = (i-s) % m, (i+s) % m
        for x in (a*m+b, b*m+a): M[i*m+i][x] += Fr(1, 2); M[x][i*m+i] += Fr(1, 2)
        for x in (a*m+i, i*m+a):
            for y in (i*m+b, b*m+i): M[x][y] += Fr(1, 2); M[y][x] += Fr(1, 2)
    return M
def comb(*ts):
    n = len(ts[0][1]); return [[sum((c*M[p][q] for c, M in ts), Fr(0)) for q in range(n)] for p in range(n)]
def PT(M, m=5): return [[M[(p//m)*m+q % m][(q//m)*m+p % m] for q in range(m*m)] for p in range(m*m)]
def pair(M, h, m=5): return sum(M[p][q]*h(p//m, p % m, q//m, q % m) for p in range(m*m) for q in range(m*m) if M[p][q])
def hF(al, b1, b2, g1, g2):
    def h(i, k, j, l):
        a, b = sorted((i, k)), sorted((j, l))
        if a == b: return Fr(al) if i == k else Fr((b1 if (i-k) % 5 in (1, 4) else b2), 2)
        if i == k and j == l: return Fr(g1 if (i-j) % 5 in (1, 4) else g2)
        return Fr(0)
    return h
sec('T1-3')
def horn(x): return sum(a*a for a in x)-2*sum(x[i]*x[(i+1) % 5] for i in range(5))+2*sum(x[i]*x[(i+2) % 5] for i in range(5))
for x in itertools.product(range(-1, 3), repeat=5):
    a, b, c, d, e = x; ck(horn(x) == (a-b+c-d+e)**2+4*b*e+4*a*(d-e) == (a-b+c+d-e)**2+4*b*d+4*c*(e-d), 'horn copositive')
HH = hF(1, -1, 1, 0, 0); H0 = lambda i, k, j, l: Fr((i == j and k == l)+(i == l and k == j), 2)
for _ in range(20):
    z = [G(rnd.randint(-3, 3), rnd.randint(-3, 3)) for _ in range(5)]; co = [rnd.randint(-4, 4) for _ in range(5)]; h = hF(*co); tot = G(0)
    for i, k, j, l in itertools.product(range(5), repeat=4):
        if h(i, k, j, l): tot = tot+z[i].c()*z[k].c()*z[j]*z[l]*G(h(i, k, j, l))
    ck(tot.b == 0 and tot.a == sum(a*b for a, b in zip(co, F5(z))), 'hF')
M_, H1, H2 = Md(), Mh(1), Mh(2); TT = {1: T3(1), 2: T3(2)}
for (a, b), tr in (((Fr(1, 11), Fr(6, 55)), Fr(-1, 11)), ((Fr(81, 905), Fr(100, 905)), Fr(-19, 181))):
    S = comb((a, M_), (b*bad(1, 2), H1)); ck(PT(S) == S and ldl(S) == (True, 10), 'W'); ck(sum(S[p][p] for p in range(25)) == 1 == pair(S, H0)); ck(pair(S, HH) == tr)
    ck(4*a-b > 0 and (4*a-b)**2 > 5*b*b)
as_, bs = r5*Fr(1, 25), S5(Fr(1, 5), Fr(-1, 25)); ck(5*as_+5*bs == 1 and 4*as_ == bs*(r5+1) and 5*as_ == r5*Fr(1, 5) and 5*bs == S5(1, Fr(-1, 5)))
w5 = S5(Fr(1, 2), Fr(1, 10)); ck(w5+w5*(r5-1) == S5(Fr(1, 2), Fr(1, 2)) and not w5+w5*(r5-1) == S5(Fr(9, 10), Fr(1, 10)), 'mass')

sec('T1-4')
def pm(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items(): k = tuple(sorted(a+b)); r[k] = r.get(k, 0)+x*y
    return {k: v for k, v in r.items() if v}
def pa(*ps):
    r = {}
    for p in ps:
        for k, v in p.items(): r[k] = r.get(k, 0)+v
    return {k: v for k, v in r.items() if v}
ps = lambda c, p: {k: c*v for k, v in p.items()}; V = lambda *n: {(n,): 1}
X, Y, DX, DY = [[V(c, i) for i in range(5)] for c in 'xyuv']; s_ = [pa(pm(X[i], X[i]), pm(Y[i], Y[i])) for i in range(5)]; ds = [pa(pm(DX[i], DX[i]), pm(DY[i], DY[i])) for i in range(5)]
pi = [pa(pm(X[i], DX[i]), pm(Y[i], DY[i])) for i in range(5)]; qi = [pa(pm(X[i], DY[i]), ps(-1, pm(Y[i], DX[i]))) for i in range(5)]; sq = lambda p: pm(p, p); parts = []
def Sij(i, j, sg):
    return [sq(pa(pm(A[i], B[j]), ps(sg, pm(C[j], D[i])))) for A, B, C, D in ((X, DX, X, DX), (X, DY, Y, DX), (Y, DX, X, DY), (Y, DY, Y, DY))]
cnt = 1+5; lhs = [ps(3, sq(pa(*pi)))]+[sq(q) for q in qi]
for i in range(5): lhs += Sij(i, (i+1) % 5, -1)+[ps(bad(3, 2), y) for y in Sij(i, (i+2) % 5, 1)]; cnt += 8
def quad(i, j): return pa(pm(s_[i], ds[j]), pm(s_[j], ds[i]), ps(4, pm(pi[i], pi[j])))
rhs = pa(*[ps(1, quad(i, i)) for i in range(5)], *[ps(2, quad(i, (i+1) % 5)) for i in range(5)], *[ps(6, quad(i, (i+2) % 5)) for i in range(5)])
L4 = pa(*lhs); ck(cnt == 46 and ps(2, L4) == rhs, '46'); ck(len(L4) == 145, len(L4)); ck((4*3-3)**2 > 9*5)

sec('T1-5')
prs = [(a, b) for a in range(5) for b in range(a, 5)]; ck(len(prs)**2 == 225 and 5*32*2 == 320)
ev = [(p, q) for p in prs for q in prs if all((p+q).count(i) % 2 == 0 for i in range(5))]; ck(len(ev) == 35 and all(p == q or p[0] == p[1] and q[0] == q[1] for p, q in ev))
orb = {min(tuple(sorted([tuple(sorted(((x+s) % 5) for x in p)), tuple(sorted(((x+s) % 5) for x in q))])) for s in range(5)) for p, q in ev}; ck(len(orb) == 5, 'orbits')
cutv = lambda z, w, d: [x*Fr(1, d) for x in t2(F5, gv(*z), gv(*w))]
vD = cutv((1, 0, 0, 0, 0), (0, 1, 0, 0, 0), 2); vC = cutv((1, (0, -1), 0, 0, 0), ((0, -1), 1, 0, 0, 0), 4)
vA = cutv((5, 4, 4, 5, 0), (5, 4, -4, -5, 0), 4); vB = cutv((10, -9, (0, 9), (0, -10), 0), (10, -9, (0, -9), (0, 10), 0), 4)
ck(vD == [0, 1, 0, 1, 0] and vC == [1, 1, 0, 3, 0]); ck(vA == [2643, 2144, -1425, 2144, -1425] and vB == [49683, 42039, -26200, 55161, 26200], (vA, vB))
fk = lambda Ca, C1, C2: [Ca-C2, C1-C2, -C2, C1, 0]
def cone(l1, c1, l2, c2, lc): return [l1*x+l2*y+lc*z for x, y, z in zip(c1, c2, vC)]
initial = (9708018, 8749358, 2986800); ck(cone(1048, vA, 57, vB, bad(1119423, 1119424)) == fk(*initial), 'farkas')
vA2 = cutv((14, 11, 11, 14, 0), (14, 11, -11, -14, 0), 4); vB2 = cutv((11, -10, (0, 10), (0, -11), 0), (11, -10, (0, -10), (0, 11), 0), 4)
ck(vA2 == [159171, 127655, -85848, 127655, -85848] and vB2 == [73923, 62600, -38841, 82600, 38841]); sep = (7224429673, 6492373053, 2222948112); ck(cone(12947, vA2, 28616, vB2, 825314056) == fk(*sep), 'separated')
ck(3*sep[2]*1618003-1493400*sep[0] == 1246868522808 and Fr(3*initial[2], initial[0]) == Fr(1493400, 1618003))
def starB(C): return Fr(3*C[2], C[0])
def ab(C, a, b): ck(b*C[0] >= a*C[1] and C[1] > 0); return 1-5*a*starB(C)
W1b, W2b = ab(initial, Fr(1, 11), Fr(6, 55)), ab(initial, Fr(81, 905), Fr(100, 905)); ck((W1b, W2b) == (Fr(10331033, 17798033), Fr(171893143, 292858543)))
s5, s7 = isq(5), isq(7); K = 10**30
def one_minus(c): return K-(c.numerator*s5)//(5*c.denominator)
ck(one_minus(starB(initial))//10**20 == 5872264862 and one_minus(starB(sep))//10**20 == 5871787825, (one_minus(starB(initial))//10**20, one_minus(starB(sep))//10**20))

sec('Separated')
# For the two minimizing squared lengths x,y, compare integer coefficients
# in (y-x)(1+x+y) after reducing x^2+x=1 and y^2+y=3/2.
ck(Fr(3,2)-1 == Fr(bad(1,2),2), 'shared length')
ck(2*Fr(1,4)**2+3*Fr(1,6)**2 == Fr(5,24) < Fr(9,25), 'fourth traces')
def C_xy(x, y):
    lA, lB, lC = 1+2*y, 1+2*x, (1+2*x)*(1+2*y-y*y)
    A = [3*(1+x*x), 6*x-x*x, -(1+2*x), 6*x-x*x, -(1+2*x)]; B = [3*(1+y*y), 6*y-y*y, -(1+2*y), 6*y+y*y, 1+2*y]; return [lA*p+lB*q+lC*r for p, q, r in zip(A, B, vC)]
for x in range(0, 7):
    for y in range(0, 7):
        v = C_xy(Fr(x), Fr(y)); C2 = -v[2]; Ca = v[0]+C2; ck(v[4] == 0 and v[1]+C2 == v[3]); ck(C2 == 2*(1+2*x)*(1+2*y))
        ck(Ca*Fr(1, 3)*Fr(1, 1) == C2*(Fr(1+x*x, 2*(1+2*x))+Fr(3+3*y+y*y, 3*(1+2*y))), 'sep')
for t, u in ((Fr(4, 5), Fr(9, 10)), (Fr(11, 14), Fr(10, 11))):
    zA = (1, G(t), G(t), 1, 0); wA = (1, G(t), G(-t), -1, 0); zB = (1, G(-u), G(0, u), (0, -1), 0); wB = (1, G(-u), G(0, -u), (0, 1), 0); x, y = t*t, u*u
    ck(cutv(zA, wA, 4) == [3*(1+x*x), 6*x-x*x, -(1+2*x), 6*x-x*x, -(1+2*x)] and cutv(zB, wB, 4) == [3*(1+y*y), 6*y-y*y, -(1+2*y), 6*y+y*y, 1+2*y])
xs = S5(Fr(-1, 2), Fr(1, 2)); ck(2*xs == r5-1 and S5(1)-xs == xs*xs)
ck(all((4+2*y*y-0) >= 0 for y in range(3)) and Fr(8, 4) == 3-Fr(2, 2) and Fr(-2, 4) == -Fr(1, 2))
den = 3*s5+2*s7+K; closed = K-(12*s5*K)//(5*den); d10 = closed//10**20
ck((closed+5*10**19)//10**20 == bad(5871781318,5871781319))
rec = Fr(one_minus(starB(initial))-one_minus(starB(sep)), one_minus(starB(initial))-closed); ck(Fr(9865, 10000) < rec < Fr(9866, 10000), 'fraction of improvement')
ck(Fr(1)+Fr(1, 2)-Fr(3, 2) == 0)

sec('T1-6')
sg1 = comb((Fr(18, 210), M_), (Fr(22, 210), H1), (Fr(2, 210), H2), (Fr(1, 210), TT[1])); sg2 = comb((Fr(35, 400), M_), (Fr(41, 400), H1), (Fr(4, 400), H2), (Fr(5, 400), TT[1]), (Fr(2, 400), TT[2]))
for s in (1, 2): ck(PT(TT[s]) == TT[s] and PT(Mh(s)) == Mh(s) and {x for r in TT[s] for x in r} <= {0, Fr(1, 2), 1})
for S, t in ((sg1, Fr(-1, 21)), (sg2, Fr(-1, 40))):
    ck(PT(S) == S and ldl(S) == (True, 15) and all(S[p][q] == S[q][p] for p in range(25) for q in range(25))); ck(sum(S[p][p] for p in range(25)) == 1 == pair(S, H0)); ck(pair(S, HH) == bad(t, -t), 'horn'); ck(all(S[p][q] == S[(p % 5)*5+p//5][q] for p in range(25) for q in range(25)))
def shield(m, s, sgn):
    M = blank(m)
    for i in range(m):
        z = [0]*m; z[(i+s) % m] += 1; z[(i-s) % m] += sgn; w = [int(j == i) for j in range(m)]
        zz = [z[a]*z[b] for a in range(m) for b in range(m)]; ww = [w[a]*w[b] for a in range(m) for b in range(m)]; zw = [z[a]*w[b]+w[a]*z[b] for a in range(m) for b in range(m)]
        for p in range(m*m):
            for q in range(m*m):
                v = zz[p]*ww[q]+ww[p]*zz[q]+zw[p]*zw[q]
                if v: M[p][q] += Fr(v, 2)
    return M
for m in (5, 6, 7):
    for s in range(1, (m+1)//2):
        for sgn in (1, -1): ck(shield(m, s, sgn) == comb((Fr(2), Mh(s, m)), (Fr(sgn), T3(s, m))), ('shield', m, s))
        ck(PT(T3(s, m), m) == T3(s, m))
for _ in range(10):
    co = [rnd.randint(-5, 5) for _ in range(5)]; s = rnd.choice((1, 2)); sgn = rnd.choice((1, -1)); tot = Fr(0)
    for i in range(5):
        z = [G(0)]*5; z[(i+s) % 5] = G(1); z[(i-s) % 5] = G(sgn); w = [G(int(j == i)) for j in range(5)]; tot += sum(a*b for a, b in zip(co, t2(F5, z, w)))*Fr(1, 2)
    ck(tot == pair(shield(5, s, sgn), hF(*co)))
MA = shield(6, 3, 1); ck(all(x == 0 for r in shield(6, 3, -1) for x in r) and MA == comb((Fr(2), Mh(3, 6)), (Fr(1), T3(3, 6))) == comb((Fr(4), Mh(3, 6)), (Fr(0), Mh(3, 6))), 'antipodal')
def s3(C): Ca, C1, C2 = C; ck(10*Ca > 9*C1 and 35*C1 > 31*Ca); return 1-Fr(3, 7)*Fr(3*C2, Ca), 1-Fr(31, 80)*Fr(3*C2, C1)
ck(s3(initial) == (Fr(6845821, 11326021), Fr(5277203, 8749358))); p1, p2_ = s3(sep); ck((dec(p1, 6), dec(p2_, 6)) == (604387, 601967), (dec(p1, 7), dec(p2_, 7)))
n = sum(a for a, b in SEC.values()); B_ = sum(b for a, b in SEC.values())
for k, (a, b) in SEC.items(): print(f'{k:12s} checks={a:5d} bad={b}')
ok = B_ == 0 and FLO == 0 and DIV == 0
print(f'SUMMARY FloatOps={FLO} AstDiv={DIV} CHECKS={n} BAD={B_} CAUGHT={sum(b > 0 for a, b in SEC.values())}/{len(SEC)} MODE={"FORCE_FAIL" if FF else "NORMAL"} ELAPSED_MS={(time.monotonic_ns()-T0)//10**6} EXIT={0 if ok else 1}')
sys.exit(0 if ok else 1)
