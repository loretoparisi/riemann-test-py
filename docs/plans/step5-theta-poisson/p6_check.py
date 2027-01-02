"""P6 light checks (uncertified mpmath floats, deterministic, < 30 s).

1. theta_chi(1/t) = t^{3/2} theta_chi(t) for chi_{-4}.
2. theta_chi(t) = eta(it)^3 = e^{-pi t/4} prod (1 - e^{-2 pi n t})^3 (Jacobi), hence > 0.
3. Normalisation: int_0^inf theta_chi(t) t^{(s+1)/2} dt/t = (4/pi)^{(s+1)/2} Gamma((s+1)/2) L(s,chi)
   (no factor 1/2 when the sum runs over n >= 1).
4. O-FE kernel Theta_G(t) = theta(t) + c p theta(p^2 t) + p^3 theta(p^4 t), c = p^b + p^{1-b},
   satisfies Theta_G(1/(p^4 t)) = p^3 t^{3/2} Theta_G(t) exactly, and is positive.
"""
import mpmath as mp

mp.mp.dps = 30


def chi(n):
    return (0, 1, 0, -1)[n % 4]


def theta(t, N=None):
    t = mp.mpf(t)
    if N is None:
        N = int(12 / mp.sqrt(t)) + 10
    return mp.fsum(n * chi(n) * mp.exp(-mp.pi * n * n * t / 4) for n in range(1, N))


def theta_eval(t):
    t = mp.mpf(t)
    return theta(t) if t >= 1 else t ** mp.mpf(-1.5) * theta(1 / t)


def eta3(t):
    q = mp.exp(-2 * mp.pi * t)
    return mp.exp(-mp.pi * t / 4) * mp.nprod(lambda n: (1 - q ** n) ** 3, [1, mp.inf])


def L(s):
    return mp.dirichlet(s, [0, 1, 0, -1])


def check_transformation():
    return max(abs(theta(1 / mp.mpf(t)) - mp.mpf(t) ** 1.5 * theta(t)) for t in (0.3, 0.7, 1.3, 2.9))


def check_jacobi():
    return max(abs(theta(t) - eta3(t)) for t in (0.4, 1.0, 2.5))


def check_mellin(s):
    s = mp.mpf(s)
    f = lambda t: theta_eval(t) * t ** ((s + 1) / 2 - 1)
    I = mp.quad(f, [0, 0.25, 1, 4, mp.inf])
    rhs = (4 / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * L(s)
    return I, rhs


def ofe_kernel(t, p=3, b=mp.mpf("0.7")):
    c = p ** b + p ** (1 - b)
    return theta_eval(t) + c * p * theta_eval(p ** 2 * t) + p ** 3 * theta_eval(p ** 4 * t)


def check_ofe(p=3):
    err = 0
    for t in (0.05, 0.2, 1.0):
        t = mp.mpf(t)
        err = max(err, abs(ofe_kernel(1 / (p ** 4 * t)) - p ** 3 * t ** 1.5 * ofe_kernel(t)) / abs(ofe_kernel(1 / (p ** 4 * t))))
    return err


if __name__ == "__main__":
    print("transformation err", mp.nstr(check_transformation(), 5))
    print("jacobi err", mp.nstr(check_jacobi(), 5))
    for s in (0.2, 0.5, 0.9, 2.0):
        I, r = check_mellin(s)
        print("mellin s=%s" % s, mp.nstr(I, 15), mp.nstr(r, 15), "L>0:", L(s) > 0)
    print("O-FE transformation rel err", mp.nstr(check_ofe(), 5))
    print("O-FE kernel min over grid", mp.nstr(min(ofe_kernel(mp.mpf(k) / 20) for k in range(1, 60)), 5))
