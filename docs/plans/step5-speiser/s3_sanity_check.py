# S3 trivial sanity check: on sigma=1/2, Re F'/F = -Re gamma_F'/gamma_F (<0) for any F with exact FE
# (L(s,chi_-4); O-FE, whose conductor is 4p^2 so gamma_G = p^{s} gamma). Speiser/Levinson-Montgomery mechanism.
import mpmath as mp
mp.mp.dps = 30
chi = [0,1,0,-1]
L  = lambda s: mp.dirichlet(s, chi)
Ld = lambda s: mp.dirichlet(s, chi, derivative=1)
def glog(s):  # gamma'/gamma for gamma(s)=(pi/4)^{-(s+1)/2} Gamma((s+1)/2)
    return -mp.log(mp.pi/4)/2 + mp.digamma((s+1)/2)/2
p, b0 = 3, mp.mpf('0.7')
def G_over(s):  # G'/G for O-FE: L(s)(1+p^{b0-s})(1+p^{1-b0-s})
    r = lambda a: -mp.log(p)*p**(a-s)/(1+p**(a-s))
    return Ld(s)/L(s) + r(b0) + r(1-b0)
print("L(1/2,chi_-4) =", L(mp.mpf('0.5')), "(positive, alternating series)")
for t in [10, 25.3, 57.1]:
    s = mp.mpc(0.5, t)
    print("t=",t," Re L'/L=",mp.nstr(mp.re(Ld(s)/L(s)),14)," -Re g'/g=",mp.nstr(-mp.re(glog(s)),14),
          " Re G'/G=",mp.nstr(mp.re(G_over(s)),14)," -Re g'/g - log p=",mp.nstr(-mp.re(glog(s))-mp.log(p),14))
