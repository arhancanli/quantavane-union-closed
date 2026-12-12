# D2 step 38: C2 design probe (float, NOT a certificate): optimal-slope margin m(a) = max_lam min_x [k h(a) + lam (x-a) - psi_a(x)]
import numpy as np
L=np.log(2); r=0.69090773872540775; qL=(1-r)*np.log(1+r); tau=(0.5-r*r)/(r*r*(1-r)**2); K=0.39; C=13/25
def h(x): x=np.clip(x,1e-300,1-1e-16); return -x*np.log(x)-(1-x)*np.log(1-x)
def phi(x): return np.sqrt(h(x*x*(1+tau*(1-x)**2))/L)
def R(x): return (h(r*x)+qL*phi(x)-x*h(r)-r*h(x))/qL
xs=np.concatenate([np.logspace(-14,-3,400),np.linspace(1e-3,1,40000)]); Rx=R(xs)
out=[]
for a in np.linspace(1/12,2/3,120):
    psi=(xs-a+K)*h(xs)-C*Rx; c=K*h(np.array([a]))[0]
    lams=np.linspace(-3,3,6001)
    # margin for each lam: min_x c + lam(x-a) - psi
    best=-1;bl=0
    for lam in lams[::10]:
        m=(c+lam*(xs-a)-psi).min()
        if m>best: best,bl=m,lam
    for lam in np.linspace(bl-0.01,bl+0.01,201):
        m=(c+lam*(xs-a)-psi).min()
        if m>best: best,bl=m,lam
    out.append((a,best,bl,K*h(np.array([a]))[0]/a))
o=np.array(out); i=o[:,1].argmin()
print(f"optimal-slope margin: min over a = {o[i,1]:.3e} at a={o[i,0]:.4f}; at a=1/12 {o[0,1]:.3e}, a=0.5 {o[np.abs(o[:,0]-.5).argmin(),1]:.3e}, a=2/3 {o[-1,1]:.3e}")
print("a, margin, lam*, Gcov-slope(+d0):", "; ".join(f"{a:.3f},{m:.2e},{l:.4f},{g:.4f}" for a,m,l,g in o[::12]))
