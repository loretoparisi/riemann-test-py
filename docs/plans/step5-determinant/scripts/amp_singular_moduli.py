# T3: 1728 - j(tau_d) for class-number-one d (Gross-Zagier J(-4,-d)). Check: every prime factor p <= d and
# p non-split in Q(i) and in Q(sqrt -d). Exact factorisation => product formula is an IDENTITY.
import sympy, math
J = {3:0, 7:-3375, 8:8000, 11:-32768, 19:-884736, 43:-884736000, 67:-147197952000, 163:-262537412640768000}
for d, j in J.items():
    v = 1728 - j; f = sympy.factorint(v)
    ok = all(p <= d and (p == 2 or p % 4 == 3) and (p == d or sympy.jacobi_symbol(-d % p, p) != 1 if p > 2 else True) for p in f)
    print(d, v, f, "support ok:", ok, " log|v|=%.3f pi*sqrt(d)=%.3f" % (math.log(abs(v)), math.pi*math.sqrt(d)))
