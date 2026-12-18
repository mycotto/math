"""Exact finite specialization of traces on a Legendre curve.
No external dependencies. Arithmetic in F_p[w]/(w^2-h) or F_p[w]/(w^3-w-h).
For g(x)=x^m-s the divisor cut out by g=0 and y=H(x) is summed
by replacing g by (f-H^2)/g and negating H, until its degree is one.
No proposed trace formula is used in the reduction.
"""


class Field:
    def __init__(self,p,h,cubic=False):
        self.p=p; self.h=h
        n=3 if cubic else 2
        if cubic:assert all((x**3-x-h)%p for x in range(p))
        else:assert pow(h,(p-1)//2,p)==p-1
        self.q=p**n
        el=range(self.q)
        def conv(i,j):
            c=[0]*(2*n-1)
            for a in range(n):
                for b in range(n):
                    c[a+b]+=(i//p**a%p)*(j//p**b%p)
            for a in range(2*n-2,n-1,-1):
                c[a-n]+=c[a]*h
                if cubic:c[a-n+1]+=c[a]
            return sum((c[i]%p)*p**i for i in range(n))
        self.add=[[sum((i//p**a+j//p**a)%p*p**a for a in range(n)) for j in el] for i in el]
        self.mul=[[conv(i,j) for j in el] for i in el]
        self.neg=[r.index(0) for r in self.add]
        self.inv=[None]+[r.index(1) for r in self.mul[1:]]
    def power(self,x,n):
        assert n>=0
        u=1
        while n:
            if n&1:u=self.mul[x][u]
            x=self.mul[x][x];n//=2
        return u

def trim(f):
    while f and f[-1]==0:f.pop()
    return f

class Legendre:
    def __init__(self,F,t):
        self.F=F;self.t=t
        assert t not in [0,1]
        self.b=F.add[1][t]
        self.f=[0,t,self.b,1]
    def polyadd(self,f,g):
        z=[0]*max(len(f),len(g));z[:len(f)]=f
        for i,x in enumerate(g):z[i]=self.F.add[z[i]][x]
        return trim(z)
    def scale(self,f,c):
        row=self.F.mul[c]
        return trim([row[a] for a in f])
    def prod(self,f,g):
        z=[0]*(len(f)+len(g)-1)
        plus=self.F.add
        for i,x in enumerate(f):
            if x:
                row=self.F.mul[x]
                for j,y in enumerate(g):z[i+j]=plus[z[i+j]][row[y]]
        return trim(z)
    def div(self,f,g):
        # Polynomial long division by a monic polynomial.
        assert g[-1]==1
        r=f[:];n=len(f)-len(g)+1;q=[0]*n
        F=self.F
        while len(r)>=len(g):
            k=len(r)-len(g); c=q[k]=r[-1];row=F.mul[F.neg[c]]
            for j,y in enumerate(g):r[k+j]=F.add[r[k+j]][row[y]]
            trim(r)
        return q,r
    def power_mod(self,f,n,g):
        r=[1]
        while n:
            if n&1:r=self.div(self.prod(r,f),g)[1]
            n//=2
            if n:f=self.div(self.prod(f,f),g)[1]
        return r
    def check(self,P):
        if P is None:return
        F=self.F;a=F.add;m=F.mul
        x,y=P
        assert m[y][y]==m[x][m[a[x][1]][a[x][self.t]]]
    def neg(self,P):
        return None if P is None else (P[0],self.F.neg[P[1]])
    def add(self,P,R):
        if P is None:return R
        if R is None:return P
        F=self.F;a=F.add;m=F.mul;neg=F.neg
        x,y=P;X,Y=R
        if x==X:
            if a[y][Y]==0:return None
            assert y==Y
            num=a[self.t][a[m[m[3%F.p][x]][x]][m[m[2][self.b]][x]]]
            den=a[y][y]
        else:num=a[Y][neg[y]];den=a[X][neg[x]]
        l=m[num][F.inv[den]]
        u=a[m[l][l]][neg[a[self.b][a[x][X]]]]
        v=a[neg[y]][m[l][a[x][neg[u]]]]
        self.check((u,v))
        return (u,v)
    def times(self,n,P):
        if n<0:return self.times(-n,self.neg(P))
        R=None
        while n:
            if n&1:R=self.add(R,P)
            P=self.add(P,P);n//=2
        return R
    def reduce(self,g,H,verbose=False):
        F=self.F
        H=self.div(H,g)[1]
        log=[]
        while len(g)>2:
            old=len(g)
            fmh=self.polyadd(self.f,self.scale(self.prod(H,H),F.p-1))
            v,rest=self.div(fmh,g)
            assert not rest and v and len(v)<old
            g=self.scale(v,F.inv[v[-1]])
            H=self.scale(self.div(H,g)[1],F.p-1)
            log.append((len(g)-1,len(H)-1))
        P=None if len(g)==1 else (F.neg[g[0]],H[0] if H else 0)
        self.check(P)
        if verbose:print('  degree path (g,H):',log)
        return P

def run(p,h,f0,n,s,verbose=False,cubic=False):
    F=Field(p,h,cubic)
    r=p**f0; d=r+1; Q=r**(2*n+1); D=Q+1; m=D//d
    E=Legendre(F,F.power(s,d))
    g=[F.neg[s]]+[0]*(m-1)+[1]
    H=trim([0]+E.power_mod([1,1],D//2,g))
    print('field,p,h,f0,n,s,r,D,m,t =',F.q,p,h,f0,n,s,r,D,m,E.t)
    T=E.reduce(g,H,verbose)
    y=F.mul[s][F.power(F.add[s][1],d//2)]
    P=(s,y);E.check(P)
    predicted=E.add(E.times((-r)**n,P),E.times(n,(0,0)))
    old=E.times(-(r**n),P)
    residual=E.times(4,E.add(T,E.neg(old)))
    print('  P',P,'trace',T,'signed formula',predicted,'fixed negative',old,'4*(trace - fixed negative)',residual)
    assert T==predicted
    return residual

def direct61():
    # Independent summation, using all 61 roots, in a field of size 3^30.
    # A root of X^10+X^7+X^6+X^5+X^4+X^3+1 has order 61.
    # ord_61(27)=10 verifies irreducibility once z^61=1 is checked.
    F=Field(3,1,True)
    assert min(j for j in range(1,61) if pow(27,j,61)==1)==10
    a,m=F.add,F.mul
    def emb(k):return (k,)+(0,)*9
    def add(x,y):return tuple(a[i][j] for i,j in zip(x,y))
    def sub(x,y):return tuple(a[i][F.neg[j]] for i,j in zip(x,y))
    def mul(x,y):
        z=[0]*19
        for i,c in enumerate(x):
            if c:
                row=m[c]
                for j,b in enumerate(y):z[i+j]=a[z[i+j]][row[b]]
        for i in range(18,9,-1):
            c=F.neg[z[i]]
            for j in (0,3,4,5,6,7):z[i-10+j]=a[z[i-10+j]][c]
        return tuple(z[:10])
    def power(x,n):
        y=emb(1)
        while n:
            if n&1:y=mul(x,y)
            n//=2
            if n:x=mul(x,x)
        return y
    def div(x,y):
        assert y!=emb(0)
        return mul(x,power(y,27**10-2))
    z=(0,1)+(0,)*8
    assert power(z,61)==emb(1)
    s=emb(9); v=power(s,4)
    assert v==emb(20)
    # Here v=-1 would remove the x^2 term, but the general formula is used.
    B=add(emb(1),v)
    def plus(P,R):
        if P is None:return R
        if R is None:return P
        x,y=P; u,w=R
        if u==x:
            if add(y,w)==emb(0):return None
            slope=div(sub(v,mul(B,x)),add(y,y))
        else:slope=div(sub(w,y),sub(u,x))
        X=sub(sub(sub(mul(slope,slope),B),x),u)
        Y=sub(mul(slope,sub(x,X)),y)
        return X,Y
    def on_curve(P):
        if P is None:return True
        x,y=P
        return mul(y,y)==mul(x,mul(add(x,emb(1)),add(x,v)))
    T=None; roots=set()
    for j in range(61):
        x=mul(power(s,3),power(z,j));roots.add(x)
        assert power(x,61)==s
        R=x,mul(x,power(add(x,emb(1)),122))
        assert on_curve(R)
        T=plus(T,R)
        assert on_curve(T)
    assert len(roots)==61 and T==(emb(16),emb(7))
    P=(s,mul(s,power(add(s,emb(1)),2)))
    assert P==(emb(9),emb(13))
    U=None
    for _ in range(9):U=plus(U,P)
    assert U==T
    diff=plus(T,U)
    diff=plus(diff,diff);diff=plus(diff,diff)
    assert diff==(emb(0),emb(0))
    print('Direct sum of all 61 points over F_(3^30) = (16,7); 4*(T+9P) = (0,0), not O.')

if __name__=='__main__':
    direct61()
    for n in [1,2]:
        r=run(3,1,1,n,9,verbose=(n==2),cubic=True)
        assert r==[None,(0,0)][n-1]
    assert run(5,2,1,1,5,cubic=True) is None
    assert run(5,2,1,2,5,cubic=True)==(124,31)
    run(3,1,2,1,9,cubic=True)
