"""Round 2 (s5det): which zero-free region does the balance m*R <= E(m,x) give
when m grows slowly and/or per-lift losses grow with m?

Model (all logs natural, L = log x, u = log L):
  * Balance => one-sided bound  R(x) <= eta(x) := min_{1<=m<=mmax(x)} E0(x)*g(m)/m.
  * A zero rho = beta + i*gamma, |gamma| ~ T, forces (explicit formula for
    primeError = int S(t) t^-2 dt) R(x) ~ -2 Re x^{rho-1}/(rho(rho-1)), i.e. values
    >= c * x^{beta-1} / T^{2+C} on a positive proportion of every log-window of
    length 2*pi/T.  C = 0 is the single-zero model; C > 0 is a Turan-type penalty
    for cancellation by other zeros (HYPOTHETICAL one-sided quantitative Landau).
  * Zero excluded iff exists x: (1-beta) L < -log eta(L) - K,  K = (2+C) log T.
    delta*(T) = max_L (-log eta(L) - K)/L  = largest excluded 1-beta.
Compare with dlVP  c/log T  and  VK  c/((log T)^{2/3}(log log T)^{1/3}).
"""
import math

def best(neglogeta, K, umax=700.0, n=70001):
    """max over u=log L in (0,umax] of (neglogeta(L,u)-K)/L; returns (delta, L*)."""
    bd, bL = 0.0, None
    for i in range(1, n):
        u = umax * i / (n - 1)
        L = math.exp(u)
        v = neglogeta(L, u) - K
        if v > 0:
            d = v / L
            if d > bd:
                bd, bL = d, L
    return bd, bL

def mk(models):
    return models

E0_poly = lambda u: 6 * u          # log E0 = 6 log L  (log^6 b overhead with log b ~ log x; optimistic)

def g1_logpow(A):                   # g=1 (m-independent loss), m = L^A
    return lambda L, u: A * u - E0_poly(u)

def g1_expow(a):                    # g=1, m = exp(L^a)  (capped at sqrt x)
    return lambda L, u: min(L ** a, 0.5 * L) - E0_poly(u)

def g1_power(theta, eps=0.01):      # published-type: m = x^theta, E0 = x^{6 eps}
    return lambda L, u: (theta - 6 * eps) * L

def g_alpha(alpha, a):              # g = m^alpha, m = exp(L^a)
    return lambda L, u: (1 - alpha) * min(L ** a, 0.5 * L) - E0_poly(u)

def g_linear(L, u):                 # g = m (O1, proved for factorised certificates): m cancels
    return 0.0 - E0_poly(u)

def g_exp(c):                       # g = e^{c m}: best m = 1/c
    def f(L, u):
        m = max(1.0, 1.0 / c)
        return math.log(m) - c * m - E0_poly(u)
    return f

def hybrid(rho_fun, a):             # E = E0 (1 + rho(x) m), m = exp(L^a)
    def f(L, u):
        logm = min(L ** a, 0.5 * L)
        lr = rho_fun(L)             # log rho
        # -log(E0(1+rho m)/m) = logm - log(1 + exp(lr+logm)) - log E0
        z = lr + logm
        l1p = z + math.log1p(math.exp(-z)) if z > 0 else math.log1p(math.exp(z))
        return logm - l1p - E0_poly(u)
    return f

MODELS = [
    ("g=1  m=(logx)^8", g1_logpow(8)),
    ("g=1  m=(logx)^20", g1_logpow(20)),
    ("g=1  m=exp((logx)^0.4)", g1_expow(0.4)),
    ("g=1  m=exp((logx)^0.5)", g1_expow(0.5)),
    ("g=1  m=exp((logx)^0.6)", g1_expow(0.6)),
    ("g=1  m=exp((logx)^0.7)", g1_expow(0.7)),
    ("g=1  m=x^0.5 (published)", g1_power(0.5)),
    ("g=m^0.5 m=exp((logx)^0.5)", g_alpha(0.5, 0.5)),
    ("g=m (O1)   any m", g_linear),
    ("g=e^m      opt m", g_exp(1.0)),
    ("hyb rho=0.01 m=exp(L^.7)", hybrid(lambda L: math.log(0.01), 0.7)),
    ("hyb rho=e^-L^.5 m=exp(L^.7)", hybrid(lambda L: -L ** 0.5, 0.7)),
]

def main():
    Ts = [1e3, 1e6, 1e12, 1e30, 1e100, 1e300]
    for C in (0.0, 2.0):
        print(f"\n=== Turan penalty C = {C} ===")
        print(f"{'model':32s} " + " ".join(f"T=1e{int(round(math.log10(T))):<5d}" for T in Ts))
        for name, f in MODELS:
            row = []
            for T in Ts:
                K = (2 + C) * math.log(T) - math.log(2)
                d, L = best(f, K)
                row.append(d)
            print(f"{name:32s} " + " ".join(f"{d:10.3e}" for d in row))
        lt = [math.log(T) for T in Ts]
        print(f"{'[ref] dlVP 1/logT':32s} " + " ".join(f"{1/l:10.3e}" for l in lt))
        print(f"{'[ref] VK 1/(l^2/3 ll^1/3)':32s} " + " ".join(
            f"{1/(l**(2/3)*math.log(l)**(1/3)):10.3e}" for l in lt))
    # normalised exponents: fit delta* ~ (log T)^{-e} between T=1e30 and 1e300, C=0
    print("\nfitted exponent e in delta* ~ (log T)^-e  (C=0, T in [1e30,1e300]); dlVP e=1, VK e=2/3")
    for name, f in MODELS:
        d1, _ = best(f, 2 * math.log(1e30)); d2, _ = best(f, 2 * math.log(1e300))
        if d1 > 0 and d2 > 0:
            e = -math.log(d2 / d1) / math.log(math.log(1e300) / math.log(1e30))
            print(f"  {name:32s} e = {e:6.3f}")
        else:
            print(f"  {name:32s} no region (delta* = 0)")

if __name__ == "__main__":
    main()

def asymptotic_fit():
    """Exponent e with delta* ~ (log T)^-e for log T in [1e5, 1e6] (T = exp(1e6)); C=0."""
    print("\nasymptotic fitted exponent, log T in [1e5,1e6]  (theory for m=exp(L^a), g=1: e=(1-a)/a)")
    for name, f in MODELS:
        d1, _ = best(f, 2e5, umax=120.0, n=120001); d2, _ = best(f, 2e6, umax=120.0, n=120001)
        if d1 > 0 and d2 > 0:
            print(f"  {name:32s} e = {-math.log(d2/d1)/math.log(10):6.3f}")
        else:
            print(f"  {name:32s} delta* = 0 on this grid (no region, or < e^-e^120)")

if __name__ == "__main__":
    asymptotic_fit()
