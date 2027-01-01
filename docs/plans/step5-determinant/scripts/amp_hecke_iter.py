# T2: iterating T_p on the CM newform of y^2=x^3-x (conductor 32): f = eta(4z)^2 eta(8z)^2.
# Check a_{p^m} for inert p: 0 for odd m, (-p)^{m/2} for even m; v_p grows like m/2 but |a_{p^m}| = p^{m/2}
# exactly, so product formula on a_{p^m} is an identity (R = 0), information is local at p.
import sympy
N = 3**8 + 10
def eta_power_series(k, e, N):  # prod (1-q^{kn})^e up to q^N
    c = [0]*(N+1); c[0] = 1
    for n in range(1, N//k+1):
        for _ in range(e):
            for i in range(N, k*n-1, -1):
                c[i] -= c[i-k*n]
    return c
A = eta_power_series(4, 2, N); B = eta_power_series(8, 2, N)
# f = q * A(q) * B(q)  (q^{(8+16)/24}=q^1)
C = [0]*(N+1)
for i, x in enumerate(A):
    if x == 0: continue
    for j in range(0, N+1-i):
        if B[j]: C[i+j] += x*B[j]
a = lambda n: C[n-1]
for p in [3, 7, 11]:
    out = []
    m = 0
    while p**m <= N:
        v = a(p**m); out.append((m, v, sympy.multiplicity(p, v) if v else 'inf')); m += 1
    print(f"p={p}:", out)
for p in [5, 13, 17]:
    print(f"split p={p}: a_p={a(p)}, a_p^2-p={a(p)**2-p}, a_(p^2)={a(p*p) if p*p<=N else None}")
