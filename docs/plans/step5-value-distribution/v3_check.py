import mpmath as mp, numpy as np, time
mp.mp.dps=15
chi=[0,1,0,-1]; p=3; b0=0.8
def L(s): return mp.dirichlet(s,chi)
def F(s): return (1+mp.power(p,b0-s))*(1+mp.power(p,1-b0-s))
t0=time.time()
for sig in (0.6,0.75,0.8):
    ts=np.linspace(1,200,8001)
    aL=[];aG=[];aF=[]
    for t in ts:
        s=mp.mpc(sig,t); l=abs(L(s)); f=abs(F(s))
        aL.append(float(l)); aF.append(float(f)); aG.append(float(l*f))
    aL=np.array(aL);aG=np.array(aG);aF=np.array(aF)
    Fmax=(1+p**(b0-sig))*(1+p**(1-b0-sig)); Fmin=abs(1-p**(b0-sig))*(1-p**(1-b0-sig))
    print(f"sigma={sig}: max|L|={aL.max():.4f} at t={ts[aL.argmax()]:.2f}; max|G|={aG.max():.4f} at t={ts[aG.argmax()]:.2f}")
    print(f"   |F| range on grid [{aF.min():.4f},{aF.max():.4f}], a-priori [{Fmin:.4f},{Fmax:.4f}]")
    print(f"   mean|L|^2={np.mean(aL**2):.4f} mean|G|^2={np.mean(aG**2):.4f} ratio={np.mean(aG**2)/np.mean(aL**2):.4f}  (Dirichlet-series prediction sum|f_n|^2 n^-2s ratio below)")
    print(f"   mean|L|^4={np.mean(aL**4):.4f} mean|G|^4={np.mean(aG**4):.4f}; min|L|={aL.min():.4f} min|G|={aG.min():.2e}")
    # top-5 large-value t's overlap
    iL=set(np.round(ts[np.argsort(aL)[-40:]]).astype(int)); iG=set(np.round(ts[np.argsort(aG)[-40:]]).astype(int))
    print(f"   overlap of top-40 t (rounded) L vs G: {len(iL&iG)}/{len(iL)}")
print("cpu s",time.time()-t0)
