# T1: tensor/symmetric powers are homogeneous: det Sym^m(G) = det(G)^{m(m+1)/2} for rank 2,
# and the Sym^m vs divided-power index prod binom(m,k) has no split/inert dependence.
import sympy as sp
from math import comb
G = sp.Matrix([[3, 1], [1, 7]])  # any integral Gram matrix
x, y = sp.symbols('x y')
for m in range(1, 7):
    mons = [x**(m-k)*y**k for k in range(m+1)]
    # Gram of Sym^m on monomial basis via action of a basis change: Sym^m(A) where G = A^T A over R is not integral;
    # use the induced bilinear form <u^m,v^m> = <u,v>^m polarised: matrix of Sym^m(G) = induced matrix S with
    # S = Sym^m(G) acting on coefficient vectors.
    a, b, c, d = G
    S = sp.zeros(m+1, m+1)
    for k in range(m+1):
        img = sp.expand((a*x + c*y)**(m-k) * (b*x + d*y)**k)
        for l in range(m+1):
            S[l, k] = sp.Poly(img, x, y).coeff_monomial(x**(m-l)*y**l)
    dg = G.det()
    print(m, S.det() == dg**(m*(m+1)//2), {p: sum(sp.multiplicity(p, comb(m, k)) for k in range(m+1)) for p in [2, 3, 5, 7]})
