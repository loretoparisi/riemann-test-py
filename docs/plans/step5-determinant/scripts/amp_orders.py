# T4: CM by orders Z[f i] of conductor f (squarefree). Kronecker limit / Nakkajima-Taguchi:
#   mean_{[Q] disc -4f^2} log(|eta(tau_Q)|^4 Im tau_Q)  -  (same for f=1)
#     =?  -log f + sum_{p|f} (1-chi(p))/(p-chi(p)) * log p        (chi = chi_{-4})
# i.e. the Faltings height of E_f carries the weight 2/(p+1) at inert p, 0 at split p, with cutoff p|f.
# It is an identity (both sides exact): no inequality, no amplification over many f.
import mpmath as mp, math, sympy
mp.mp.dps = 30
def eta_abs4_im(a, b, c):
    D = b*b - 4*a*c
    tau = (-b + mp.sqrt(D)) / (2*a)
    q = mp.exp(2j*mp.pi*tau)
    e = mp.exp(2j*mp.pi*tau/24) * mp.qp(q)
    return mp.log(abs(e)**4 * tau.imag)
def forms(D):
    out = []
    a = 1
    while 3*a*a <= -D:
        for b in range(-a+1, a+1):
            if (b*b - D) % (4*a): continue
            c = (b*b - D) // (4*a)
            if c < a or (c == a and b < 0): continue
            if math.gcd(math.gcd(a, abs(b)), c) != 1: continue
            out.append((a, b, c))
        a += 1
    return out
chi = lambda p: 0 if p == 2 else (1 if p % 4 == 1 else -1)
base = eta_abs4_im(1, 0, 1)
for f in [3, 5, 7, 11, 13, 21, 15, 33, 105, 2*3*5*7*11]:
    F = forms(-4*f*f); h = len(F)
    lhs = sum(eta_abs4_im(*Q) for Q in F)/h - base
    rhs = -math.log(f) + sum((1-chi(p))/(p-chi(p))*math.log(p) for p in sympy.factorint(f))
    print(f"f={f:5d} h={h:4d}  lhs={float(lhs):+.12f}  rhs={rhs:+.12f}  diff={float(lhs)-rhs:+.1e}")
