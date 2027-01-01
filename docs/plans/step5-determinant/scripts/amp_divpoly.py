# T7: resultants / discriminants of division polynomials of E: y^2 = x^3 - x are supported on primes | 2nm.
import sympy as sp
X = sp.symbols('x')
A, B = -1, 0
f = X**3 + A*X + B
# psi_n in x only (for odd n psi_n is a polynomial in x)
psi = {0: sp.Integer(0), 1: sp.Integer(1), 2: sp.Integer(2),  # psi_2 = 2y, handle with y^2=f
       3: 3*X**4 + 6*A*X**2 + 12*B*X - A**2,
       4: 4*(X**6 + 5*A*X**4 + 20*B*X**3 - 5*A**2*X**2 - 4*A*B*X - 8*B**2 - A**3)}  # psi_4 / y
# represent psi_n = g_n * y^{e_n}; store g and parity
def g(n):
    return psi[n]
# recursion using y^2 = f, with psi_even = y*g
memo = {}
def P(n):  # returns (g, e) with psi_n = g*y^e
    if n in memo: return memo[n]
    if n in (0, 1, 3): r = (sp.expand(psi[n]), 0)
    elif n == 2: r = (sp.Integer(2), 1)
    elif n == 4: r = (sp.expand(psi[4]), 1)
    else:
        def mul(u, v):
            gg = sp.expand(u[0]*v[0]); e = u[1] + v[1]
            while e >= 2: gg = sp.expand(gg*f); e -= 2
            return (gg, e)
        def pw(u, k):
            r_ = (sp.Integer(1), 0)
            for _ in range(k): r_ = mul(r_, u)
            return r_
        k = n // 2
        if n % 2:
            t1 = mul(P(k+2), pw(P(k), 3)); t2 = mul(P(k-1), pw(P(k+1), 3))
            assert t1[1] == t2[1]; r = (sp.expand(t1[0] - t2[0]), t1[1])
        else:
            t1 = mul(P(k+2), pw(P(k-1), 2)); t2 = mul(P(k-2), pw(P(k+1), 2))
            assert t1[1] == t2[1]
            h = sp.expand(t1[0] - t2[0]); h = mul((h, t1[1]), P(k))
            # divide by 2y
            gg, e = h
            if e == 1: r = (sp.expand(gg/2), 0)
            else: r = (sp.expand(sp.cancel(gg*1/(2*f)))*1, 1) if False else (sp.cancel(gg/(2)), e-1)
    memo[n] = r; return r
for n in [3, 5, 7]:
    gn = sp.Poly(P(n)[0], X)
    print(n, "deg", gn.degree(), "disc support", sp.factorint(sp.discriminant(gn.as_expr(), X)))
for (m, n) in [(3, 5), (3, 7), (5, 7)]:
    r = sp.resultant(P(m)[0], P(n)[0], X)
    print("Res(psi_%d,psi_%d) =" % (m, n), sp.factorint(r))
