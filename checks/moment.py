import ast
import itertools
import json
import math
import sys
from pathlib import Path
from math import comb, gcd, prod
from itertools import combinations, product

ROOT = Path(__file__).resolve().parent
FAIL = sys.argv[1:] == ['--force-fail']
BAD = []
def check(flag, label):
    if not flag:
        BAD.append(label)

def audit():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding='utf8'))))
    forbidden = {'float','complex','eval','exec','compile','__import__','pow','sqrt'}
    count = sum(isinstance(x, ast.Div) or
                (isinstance(x, ast.Constant) and type(x.value).__name__ in ('float','complex')) or
                (isinstance(x, ast.Name) and x.id in forbidden) or
                (isinstance(x, ast.Attribute) and x.attr in forbidden)
                for x in nodes)
    for x in nodes:
        if isinstance(x, ast.BinOp) and isinstance(x.op, ast.Pow):
            check(isinstance(x.right, ast.Constant) and type(x.right.value) is int and x.right.value >= 0, 'power')
        if isinstance(x, ast.Import):
            check(all(a.name in ('ast','itertools','json','math','sys') for a in x.names), 'import')
        if isinstance(x, ast.ImportFrom):
            check(x.module in ('pathlib','math','itertools'), 'from')
    check(count == 0, 'ast')
    print('FloatOps=%d AstDiv=%d' % (count,sum(isinstance(x,ast.Div) for x in nodes)))

def tree_ints(x):
    return type(x) is int or (type(x) is list and all(tree_ints(y) for y in x))

def cover(n,num,den,bn,bd):
    data=json.loads((ROOT.joinpath('cover%d.json'%n)).read_text(encoding='ascii'))
    assert tree_ints(data) and len(data)==n//2
    scale=10**26
    r=range(n)
    totals=[0,0,0]
    worst=0
    for cut,(tree,basis,weights) in enumerate(data,1):
        s=[1 if i<cut else -1 for i in r]
        Q=math.factorial(n)*(1<<56)
        vertices=[]
        for k in r:
            a=0 if k<cut else cut
            assert Q%(k+1-a)==0
            vertices.append([Q//(k+1-a) if a<=i<=k else 0 for i in r])
        def make(row):
            typ,*w=row
            assert len(w)==n and min(w)>=0 and typ in (0,1,2)
            if typ==1:
                a=sum(x>0 for x in w[:cut])
                b=sum(x>0 for x in w[cut:])
                assert a*b
                M=9*10**12*a*b
                N=(a+1)*(b+1)
                k=math.isqrt(M//N)
                k+=int(k*k*N<M)
                assert (k-1)**2*N<M<=k*k*N
            def entry(i,j):
                sign=s[i]*s[j]
                v=w[i]*w[j]
                if typ==0:
                    return 10**6*v
                if typ==1:
                    return (10**6 if sign<0 else -k)*v
                return -10**6*(2+4*sign-3*int(i==j))*v
            return [entry(i,j) for i in r for j in r]+[10**6*w[i]**2 if typ==0 else 0 for i in r]
        forms=list(map(make,basis))
        links=iter(tree)
        coeff=iter(weights)
        used=set()
        if FAIL and n==5 and cut==1:
            weights[0]=[]
        def visit(V):
            nonlocal worst
            step=next(links)
            if step!=-1:
                i,j=divmod(step,n)
                assert 0<=i<j<n and all((x+y)%2==0 for x,y in zip(V[i],V[j]))
                mid=[(x+y)//2 for x,y in zip(V[i],V[j])]
                for t in (i,j):
                    visit(V[:t]+[mid]+V[t+1:])
                return
            row=next(coeff)
            a=[0]*(n*n+n)
            for k,v in row:
                assert 0<=k<len(forms) and v>=0
                used.add(k)
                a=[x+v*y for x,y in zip(a,forms[k])]
            err=max([0]+[-scale*s[i]*s[j]-a[i*n+j] for i in r for j in r])
            for q in V:
                assert min(q)>=0 and sum(q)==Q
                lhs=bd*Q*(sum(q[i]*a[n*n+i] for i in r)+err*Q)+bn*scale*sum(x*x for x in q)
                rhs=bd*scale*Q**2
                check(lhs*den<=rhs*num,('vertex',n,cut,totals[2]))
                worst=max(worst,(lhs*10**10+rhs-1)//rhs)
                totals[2]+=1
            totals[0]+=1
        visit(vertices)
        assert next(links,None) is None and next(coeff,None) is None
        totals[1]+=len(used)
    print('m=%d leaves=%d directions=%d vertices=%d ceiling=%d/10^10'%(n,*totals,worst))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def primitive(x):
    g=gcd(*x) or 1
    return tuple(t//g for t in x)

def determinant(a):
    if not a:
        return 1
    return sum((-1 if i%2 else 1)*x*determinant([row[:i]+row[i+1:] for row in a[1:]])
               for i,x in enumerate(a[0]) if x)

def rays(rows):
    d=len(rows[0])
    ans=set()
    for chosen in combinations(rows,d-1):
        z=primitive([(-1 if i%2 else 1)*determinant([r[:i]+r[i+1:] for r in chosen]) for i in range(d)])
        if any(z):
            for s in (-1,1):
                v=tuple(s*x for x in z)
                if all(dot(v,r)>=0 for r in rows):
                    ans.add(v)
    return sorted(ans)

def mm(x,y):
    cols=list(zip(*y))
    return [[dot(r,c) for c in cols] for r in x]

def spin(n):
    p=n-1
    pairs=list(product(range(n),repeat=2))
    L=n*n
    I=[[int(i==j) for j in range(L)] for i in range(L)]
    C=[[0]*L for i in range(L)]
    for t,(i,j) in enumerate(pairs):
        C[t][t]=2*p*(p+2)+2*(p-2*i)*(p-2*j)
        if i and j<p:
            C[t-n+1][t]=4*i*(p-j)
        if j and i<p:
            C[t+n-1][t]=4*j*(p-i)
    ev=[k*(k+2) for k in range(2*p,-1,-2)]
    scale=1
    for v in ev:
        scale*=abs(prod(v-u for u in ev if v!=u))
    proj=[]
    w=prod(comb(p,i) for i in range(n))
    diag=[w*w//(comb(p,i)*comb(p,j)) for i,j in pairs]
    for h,v in enumerate(ev):
        if h%2:continue
        A=I
        for u in ev:
            if u!=v:
                A=mm([[C[i][j]-u*I[i][j] for j in range(L)] for i in range(L)],A)
        k=scale//prod(v-u for u in ev if v!=u)
        P=[[k*x for x in r] for r in A]
        assert sum(P[i][i] for i in range(L))==scale*(2*p-2*h+1)
        assert all(diag[i]*P[i][j]==diag[j]*P[j][i] and P[i][j]==P[(i%n)*n+i//n][j] for i in range(L) for j in range(L))
        proj.append(P)
    tests=[]
    for l in range(n):
        tests.append(primitive([sum(P[i*n+j][(i-l)*n+j+l]*prod(range(i-l+1,i+1))*prod(range(p-j-l+1,p-j+1))
                                    for i in range(l,n) for j in range(n-l)) for P in proj]))
    dims=[2*p-2*h+1 for h in range(0,p+1,2)]
    d=len(dims)
    ident=[tuple(int(a==b) for b in range(d)) for a in range(d)]
    R=rays(ident+tests)
    targets=sorted(primitive([v*u for v,u in zip(z,dims)]) for z in R)
    mats=[[[diag[i]*x for x in r] for i,r in enumerate(P)] for P in proj]
    g=gcd(*(x for P in mats for r in P for x in r))
    mats=[[[x//g for x in r] for r in P] for P in mats]
    def generator(x,y,s):
        X=[x[i]*x[j] for i,j in pairs]
        Y=[y[i]*y[j] for i,j in pairs]
        Z=[x[i]*y[j] for i,j in pairs]
        return primitive([sum(2*a*dot(r,Z)+s*b*dot(r,Y) for a,b,r in zip(Z,X,P) if a or b) for P in mats])
    def sample():
        a=[0]*L
        for i in range(n):
            a[i*n+p-i]=(-1 if min(i,p-i)%2 else 1)*comb(p,i)
        b=[0]*L
        b[0]=1
        c=[0]*L
        c[p-1]=c[(p-1)*n]=p
        e=[0]*L
        e[(p-1)*(n+1)]=p*p
        vec=[]
        for P,dim in zip(proj,dims):
            def mass(t):
                return sum(x*h*dot(r,t) for h,x,r in zip(diag,t,P) if x)
            val=mass(a)+((p-2)**2*mass(b)+(p-2)*mass(c)+mass(e))
            vec.append((scale*w*w*dim+val)*prod(dims)//dim)
        return primitive(vec)
    return tests,targets,generator,sample()

def check_spin():
    examples=json.loads(ROOT.joinpath('spin.json').read_text(encoding='ascii'))
    assert tree_ints(examples) and len(examples)==3
    sizes=[(4,3,3),(6,4,4),(8,6,8)]
    for n,items,(nr,nh,nd) in zip([5,6,7],examples,sizes):
        rows,targets,g,example=spin(n)
        assert len(targets)==nr and len(items)==nh
        for x,y,s in items:
            assert len(x)==len(y)==n and abs(s)==1
        H=[g(*xyz) for xyz in items]
        d=len(example)
        assert any(determinant(list(q)) for q in combinations(H,d))
        dual=rays(H)
        assert len(dual)==nd
        if FAIL and n==7:
            targets[0]=tuple(-x for x in targets[0])
        for a in targets:
            check(all(dot(a,b)>=0 for b in dual),'spin-cone')
        check(example=={5:(95,179,210),6:(11305,19261,18711),7:(3801,4901,6721,8008)}[n],"example")
        signs=[dot(example,row) for row in rows]
        check(all((z<0 if i==1 else z>0) for i,z in enumerate(signs)) and min(example)>0,'spin-example')
        print('spin',n,'PPT',nr,'H',nh,'dual',nd,'example',example,'signs',signs)

def balanced(file,u,v,c,d):
    data=json.loads(ROOT.joinpath(file).read_text(encoding='ascii'))
    scale,roots,vec,records,tree=data
    assert tree_ints(data[:4]) and scale==10**13
    assert sorted(sorted(x) for x in roots)==[[0,1,2,5,6],[0,1,4,5,6],[0,3,4,5,6]]
    assert all(len(x)==6 for x in vec)
    L=60*(1<<40)
    V=[tuple(x*L//30 for x in y) for y in
       [(30,-6,-6,-6,-6,-6),(30,0,0,0,0,-30),(30,10,10,10,-30,-30),
        (30,30,-15,-15,-15,-15),(30,30,-10,-10,-10,-30),
        (30,30,0,0,-30,-30),(30,30,30,-30,-30,-30)]]
    stack=roots[::-1]
    leaves=[]
    for step in tree:
        S=stack.pop()
        if step in (-1,None):
            leaves.append(S)
            continue
        assert tree_ints(step)
        i,j,k=step
        assert i in S and j in S and i!=j and 0<=k<=len(V)
        mid=tuple(x+y for x,y in zip(V[i],V[j]))
        assert all(t%2==0 for t in mid)
        point=tuple(t//2 for t in mid)
        if k==len(V):
            V.append(point)
        assert point==V[k]
        for a in [j,i]:
            stack.append([k if t==a else t for t in S])
    assert not stack
    def estimate(i,j,y,w):
        assert len(y)==6 and all(0<=h<len(vec) and t>=0 for h,t in w)
        x,z=V[i],V[j]
        e=0
        for a in range(6):
            for b in range(a,6):
                h=0
                for k,t in w:
                    p=vec[k][a]*vec[k][b]
                    h+=t*(3*p if a==b else 4*p+2*abs(p))
                o=2*v*(x[a]*z[b]+z[a]*x[b])+u*L*(int(a==0)*(x[b]+z[b])+int(b==0)*(x[a]+z[a]))
                e=max(e,2*v*L*L*(y[a]+y[b]+2*h)-scale*o)
        return 4*v*L*L*sum(y)-6*e
    if FAIL and u:
        for rec in records:
            rec[2]=[0]*6
            rec[3]=[]
    vals={(i,j):estimate(i,j,y,w) for i,j,y,w in records}
    assert len(vals)==len(records)
    P=[dot(x,x) for x in V]
    low=None
    seen=set()
    for S in leaves:
        R=max(P[t] for t in S)
        for i,j in itertools.combinations_with_replacement(sorted(S),2):
            seen.add((i,j))
            h=dot(V[i],V[j])
            term=v*(P[i]*P[j]-R*(P[i]+P[j]-2*h))+u*L*L*h
            gap=d*L*L*vals[i,j]+4*c*scale*term
            if low is None or gap<low:
                low=gap
    bottom=4*v*scale*d*L**4
    check(low>0,('eigen',u))
    print(file,'leaves',len(leaves),'used',len(seen),'checks',15*len(leaves),'gap_floor',low*10**12//bottom,'/10^12')

def polynomial_bounds():
    for m,c,b,top,bot,cut in [(5,423,250,999,1000,3000),(6,436,280,132,125,2749),(7,447,285,981,875,2540)]:
        A=3*m*(5*c+b)
        B=b*(9+m)
        D=15000*m
        check(A>6*B and (3*A-9*B)*bot==top*D,'moment-maximum')
        check(1000*A*cut-B*cut*cut<=10**6*D,'threshold-low')
        if m>5:
            k=cut+1
            check(1000*A*k-B*k*k>10**6*D,'threshold-high')
        print('moment',m,top,bot,'d_cut',cut)
    for t in product(range(3),repeat=4):
        a,b,c,d=t
        x=int(a==b and c==d)+int(a==c and b==d)+int(a==d and b==c)
        check(x==(3 if len(set(t))==1 else 1 if all(t.count(i)%2==0 for i in range(3)) else 0),'moment-pair')
    for t in product(range(3),repeat=2):
        i,j=t
        check(sum((1+2*int(i==k))*int(i==j) for k in range(3))==5*int(i==j),'moment-second')
def main():
    if not __debug__:
        raise SystemExit("requires assertions")
    audit()
    cover(5,423,1000,1,4)
    cover(6,436,1000,28,100)
    cover(7,447,1000,285,1000)
    polynomial_bounds()
    balanced("eigen6.json",9,10,59,400)
    balanced("radial6.json",0,1,333,2000)
    check_spin()
    if BAD:
        print('first rejected',BAD[0])
    print('BAD=%d EXIT=%d'%(len(BAD),int(bool(BAD))))
    return int(bool(BAD))

if __name__=='__main__':
    sys.exit(main())
