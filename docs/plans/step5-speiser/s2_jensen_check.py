# Tiny sanity check (uncertified floats): Jensen mean of log|1+p^{b-1/2-it}| over one period
# equals (b-1/2) log p; and of log|1+p^{1/2-b-it}| equals 0.
import mpmath as mp
mp.mp.dps=30
for p,b in [(3,0.8),(5,0.6),(7,0.95)]:
    P=2*mp.pi/mp.log(p)
    for a,exp in [(b-0.5,(b-0.5)*mp.log(p)),(0.5-b,0)]:
        f=lambda t: mp.log(abs(1+mp.power(p,a-1j*t)))
        m=mp.quad(f,mp.linspace(0,P,9))/P
        print(p,b,float(a),mp.nstr(m,15),mp.nstr(exp,15),mp.nstr(abs(m-exp),3))
