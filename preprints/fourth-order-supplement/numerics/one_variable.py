import os
os.environ['OPENBLAS_NUM_THREADS']='4'
import numpy as np
from scipy.linalg import eigh, eigvalsh
L0=1/(6*np.pi**2); Lam=2*np.pi; Area=Lam**2
M=256; x=np.arange(M)*Lam/M; dx=Lam/M
kk=np.fft.fftfreq(M,1/M)
def D(f,n=1):
    return np.real(np.fft.ifft((1j*kk)**n*np.fft.fft(f)))
def T4(rho):
    r1=D(rho)/rho; r2=D(rho,2)/rho
    return L0**(2/3)/270*Area*dx*np.sum(rho**(1/3)*(r2**2-9/8*r2*r1**2+1/3*r1**4))
def Bf(rho): return 3/5*(6*np.pi**2)**(2/3)*Area*dx*np.sum(rho**(5/3))
def Pf(rho): return Area*dx*np.sum(D(np.sqrt(rho))**2)
def bloch(V,h,nth,vec=False,pad=9):
    Vh=np.fft.fft(V)/M
    pm=np.sqrt(V.max())/h+pad+ (0 if h>0.2 else 4)
    g=np.arange(-int(pm)-1,int(pm)+2)
    assert 2*g.max()<M
    Vm=Vh[(g[:,None]-g[None,:])%M]
    out=[]
    for j in range(nth):
        th=(j+.5)/nth if False else (j)/nth
        H=-Vm+np.diag(h*h*(g+th)**2)
        if vec:
            e,c=eigh(H); s=e<0; out.append((e[s],g+th,c[:,s]))
        else:
            e=eigvalsh(H); out.append(e[e<0])
    return out
def R0(V,h,nth):
    b=bloch(V,h,nth); return h**3*Area/(8*np.pi*h*h)*np.mean([np.sum(e**2) for e in b])
def dens(V,h,nth):
    b=bloch(V,h,nth,True); rho=np.zeros(M)
    for e,k,c in b:
        psi=np.exp(1j*np.outer(x,k))@c
        rho+=(np.abs(psi)**2)@(-e)/Lam
    return h**3/(4*np.pi*h*h)*rho/nth
def Th(rho,h,nth,it=60,verbose=False):
    V=(rho/L0)**(2/3)
    best=None
    X=[];F=[]
    for i in range(it):
        n=dens(V,h,nth); r=rho-n
        err=np.max(np.abs(r)/rho)
        if err<3e-12: break
        step=r/(1.5*L0*np.sqrt((rho/L0)**(2/3)))
        X.append(V.copy());F.append(step.copy())
        if len(X)>12: X.pop(0);F.pop(0)
        if len(X)>1:
            dF=np.array([F[-1]-f for f in F[:-1]]).T; dX=np.array([X[-1]-f for f in X[:-1]]).T
            g=np.linalg.lstsq(dF,F[-1],rcond=1e-13)[0]
            V=X[-1]+F[-1]-(dX+dF)@g
        else: V=V+step
    dual=Area*dx*np.sum(V*rho)-R0(V,h,nth)
    return dual,err,V,i
if __name__=="__main__":
    dens1=[("exp(0.6cos)",np.exp(0.6*np.cos(x))),
           ("1+0.4cos x+0.2 sin2x",1+0.4*np.cos(x)+0.2*np.sin(2*x)),
           ("exp(1.2cos)",np.exp(1.2*np.cos(x)))]
    for name,rho in dens1:
        B=Bf(rho);P=Pf(rho);t4=T4(rho)
        print(name,"B=%.8f P/9=%.8f T4=%.8f"%(B,P/9,t4))
        for h in [1.6,1.2,1.0,0.8,0.6,0.5,0.4,0.3]:
            dual,err,V,i=Th(rho,h,48)
            v=[Area*dx*np.sum(V*rho)-R0(V,h,nth) for nth in (192,384)]
            q=[(t-B-h*h*P/9)/h**4/t4 for t in v]
            print("  h=%.2f T_h=%.10f (density residual %.1e, it %d)  (T_h-B-h^2P/9)/(h^4 T4) = %.5f for 384 theta, %.5f for 192 theta"%(h,v[1],err,i,q[1],q[0]))
