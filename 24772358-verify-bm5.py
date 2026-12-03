"""Exact certificates for cube--cross-polytope bounds (Python standard library)."""
from fractions import Fraction as Q
from itertools import product
from math import lcm

def invert(a):
    n = len(a)
    b = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for j in range(n):
        p = next(i for i in range(j, n) if b[i][j])
        b[p], b[j] = b[j], b[p]
        pivot = b[j][j]
        b[j] = [x / pivot for x in b[j]]
        for i in range(n):
            if i != j:
                c = b[i][j]
                b[i] = [x - c*y for x, y in zip(b[i], b[j])]
    inv = [row[n:] for row in b]
    assert all(sum(Q(a[i][k])*inv[k][j] for k in range(n)) == (i == j)
               for i in range(n) for j in range(n))
    return inv

def vertex_norms(a):
    assert max(abs(x) for row in a for x in row) == 1
    inv = invert(a)
    return [(s, sum(abs(sum(v*e for v, e in zip(row, (1,) + s)))
                    for row in inv))
            for s in product((-1, 1), repeat=len(a)-1)]

a,b,c=map(Q,("0.37986","0.77352","0.26578"))
A5=[[-1,-1,1,-a,-1],[1,-1,-b,-1,-c],[-1,1,-1,-1,-b],
    [-1,-1,-1,a,1],[-a,a,1,-1,1]]
old5=[[Q(w) for w in row.split()] for row in (
    "0.792559 1 0.0387439 -1 -0.704555",
    "1 0.792092 0.999411 0.855944 1",
    "-1 -0.0773263 1 -1 0.888962",
    "0.925403 -1 1 -0.115724 -0.822648",
    "1 -0.79255 -0.999989 -0.856439 1")]
x,y=Q(324842,10**6),Q(-434446,10**6)
A6=[[1,1,1,1,1,1],[-1,x,1,y,-1,1],[-1,1,x,1,y,-1],[-1,-1,1,x,1,y],
    [-1,y,-1,1,x,1],[-1,1,y,-1,1,x]]
A7=[[1,1,1,1,1,1,1],[1,0,1,-1,-1,1,-1],[1,1,0,1,-1,-1,-1],
    [1,-1,1,0,1,-1,-1],[1,-1,-1,1,0,1,-1],[1,1,-1,-1,1,0,-1],
    [1,-1,-1,-1,-1,-1,1]]
A8=[[1,1,1,1,1,1,1,1],[-1,-1,-1,1,-1,1,1,1],[-1,1,-1,-1,1,-1,1,1],
    [-1,1,1,-1,-1,1,-1,1],[-1,1,1,1,-1,-1,1,-1],[-1,-1,1,1,1,-1,-1,1],
    [-1,1,-1,1,1,1,-1,-1],[-1,-1,1,-1,1,1,1,-1]]

if __name__=="__main__":
    D=lcm(*(v.denominator for _,v in vertex_norms(A5)))
    print("common denominator", D)
    pairs=vertex_norms(A5)
    U5=max(v for _,v in pairs)
    assert U5==Q(960055961479728125,413984761269662052)
    assert U5 < Q("2.3190612") and U5**2 < Q(27,5)
    for signs,v in pairs:
        assert (D*v).denominator==1
        print(''.join('+' if t>0 else '-' for t in signs),int(D*v))
    archive=max(v for _,v in vertex_norms(old5))
    assert archive>U5 and archive**2>Q(27,5)
    print("Xue printed dimension-5 matrix:", archive, float(archive))
    results={n:max(v for _,v in vertex_norms(M)) for n,M in ((6,A6),(7,A7),(8,A8))}
    for n,U in results.items():
        print(n,U,float(U))
        assert U**2 < Q(27*n,25)
