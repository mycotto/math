"""Exact supplementary arithmetic checks, requires SymPy.
No computation here substitutes for the geometric arguments in the note.
"""
import sympy as s

t,u,v,n = s.symbols("t u v n")
B = t+1+(3*t+1)*(u+u**2)
G = v**2+B*v-t*u**5
A = v**2+v+u**5
Q = 4*t*u**3+(7*t+2)*u**2+(4*t+2)*u+t+1
def reduce_t(f):
    return s.rem(s.expand(f), t**2-t-1, t).expand()
def equal(a,b):
    return reduce_t(a-b)==0
assert equal(B**2+4*t*u**5,(u+t)**2*Q)
assert equal(Q.subs(u,-t),-t-2)
assert equal(s.discriminant(Q,u),-480*t-320)
p={u:-t,v:-2*t-1}
assert equal(G.subs(p),0)
assert equal(A.subs(p),t+1)
assert equal((v+t*u**2).subs(p),0)
assert equal(s.rem(A*v*(u+t)**5-(v+t*u**2)**5,G,v),0)
assert s.expand(n*(5*n)**2 - n*(5*n-1)*(5*n) + (n-1)*5*n**2 - 5*n**3)==0
assert s.expand(5*n**3 - 2*5*n**2*n + 5*n**3)==0
print("9 exact discriminant, node, fifth-root, and covering identities passed.")
