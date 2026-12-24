import os
for _k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[_k]="1"
import numpy as np, sys
from numpy.polynomial import legendre as Leg
from scipy.special import roots_jacobi, gamma as Gam
from scipy.linalg import eigh, cho_factor, cho_solve

def bary(x):
    X = x[:,None]-x[None,:]; np.fill_diagonal(X,1); X/=np.max(np.abs(x))
    return 1/np.prod(X,axis=1)
def interp(x,y):
    b=bary(x); D=y[:,None]-x[None,:]; hit=np.abs(D)<1e-14
    D=np.where(hit,1.0,D); W=b/D; s=W.sum(1,keepdims=True); L=W/s
    for i in np.where(hit.any(1))[0]: L[i]=hit[i]
    n=len(x); Dm=b[None,:]/b[:,None]/np.where(np.eye(n)>0,1,x[:,None]-x[None,:]); np.fill_diagonal(Dm,0); np.fill_diagonal(Dm,-Dm.sum(1))
    return L, L@Dm
def radau_right(p):
    x,w=roots_jacobi(p-1,1,0)
    x=np.append(x,1.0)
    V=np.array([Leg.legval(x,np.eye(p)[k]) for k in range(p)]); rhs=np.zeros(p); rhs[0]=2
    w=np.linalg.solve(V,rhs); return (x+1)/2,w/2
def lobatto(p):
    c=np.zeros(p); c[-1]=1
    x=np.concatenate([[-1],np.sort(np.real(Leg.legroots(Leg.legder(c)))),[1]])
    w=2/(p*(p-1)*Leg.legval(x,c)**2); return (x+1)/2,w/2

class Density:
    def __init__(s,kind,d,par=None):
        s.kind,s.d=kind,d; s.S=2*np.pi**(d/2)/Gam(d/2)
        if kind=='gauss': s.sig=lambda r: np.pi**(-d/2)*np.exp(-r*r); s.P1=d/2.
        if kind=='power':
            q=float(par); c=Gam(q)/(np.pi**(d/2)*Gam(q-d/2)); s.q=q
            s.sig=lambda r: c*(1+r*r)**(-q)
            x,w=np.polynomial.legendre.leggauss(400); t=(x+1)*np.pi/4; w=w*np.pi/4; r=np.tan(t)
            s.P1=np.sum(w/np.cos(t)**2*s.S*r**(d-1)*q*q*r*r*c*(1+r*r)**(-q-2))
        x,w=np.polynomial.legendre.leggauss(400); t=(x+1)*np.pi/4; w=w*np.pi/4; r=np.tan(t)
        L0=np.pi**(d/2)/Gam(d/2+1)/(2*np.pi)**d; s.L0=L0
        cTF=d/(d+2)*L0**(-2/d)
        s.B1=cTF*np.sum(w/np.cos(t)**2*s.S*r**(d-1)*s.sig(r)**(1+2/d))
        s.mass=np.sum(w/np.cos(t)**2*s.S*r**(d-1)*s.sig(r))
    def rmax(s,n,tail):
        rs=np.linspace(0.1,30,30000) if s.kind=='gauss' else np.exp(np.linspace(-1,12,40000))
        m=n*s.S*rs**s.d*s.sig(rs)
        return rs[np.where(m>tail)[0][-1]]

class Grid:
    def __init__(g,den,n,E=16,p=12,tail=1e-9,mapr=None):
        d=den.d; g.den,g.n,g.d=den,n,d
        Y=den.rmax(n,tail)
        if den.kind=='gauss': f=lambda t:t; df=lambda t:np.ones_like(t); tm=Y
        else: f=np.tan; df=lambda t:1/np.cos(t)**2; tm=np.arctan(Y)
        bd=np.linspace(0,tm,E+1); xR,wR=radau_right(p); xL,wL=lobatto(p+1)
        t=[bd[1]*xR]; w=[bd[1]*wR]
        for e in range(1,E):
            H=bd[e+1]-bd[e]; w[-1][-1]+=H*wL[0]; t.append(bd[e]+H*xL[1:]); w.append(H*wL[1:].copy())
        g.t=np.concatenate(t); K=g.K=len(g.t); g.r=f(g.t)
        g.w=np.concatenate(w)*df(g.t)*den.S*g.r**(d-1)*den.sig(g.r); g.w*=n/g.w.sum()
        xq,wq=np.polynomial.legendre.leggauss(2*p+6); xq=(xq+1)/2; wq=wq/2
        def assemble(zero):
            A=np.zeros((K,K)); C=np.zeros((K,K))
            for e in range(E):
                H=bd[e+1]-bd[e]; tq=bd[e]+H*xq; rq=f(tq); ww=H*wq*df(tq)*den.S*rq**(d-1)*den.sig(rq)*n
                if e==0:
                    if zero: L,D=interp(np.append(0,xR),xq); L,D=L[:,1:],D[:,1:]
                    else: L,D=interp(xR,xq)
                    ix=np.arange(p)
                else: L,D=interp(xL,xq); ix=np.arange(e*p-1,e*p+p)
                D=D/H/df(tq)[:,None]
                A[np.ix_(ix,ix)]+=D.T@(ww[:,None]*D); C[np.ix_(ix,ix)]+=L.T@((ww/rq**2)[:,None]*L)
            return A,C
        s=1/np.sqrt(g.w); g.s=s
        A,C=assemble(False); g.A0=s[:,None]*A*s; A,C=assemble(True); g.A1=s[:,None]*A*s; g.C=s[:,None]*C*s
        g.B=den.B1*n**(1+2/d); g.P=den.P1*n
        g.U0=(n*den.sig(g.r)/den.L0)**(2/d)
        r2=g.r**2; g.lap=(r2-d) if den.kind=='gauss' else den.q*(den.q+2)*r2/(1+r2)**2-den.q*d/(1+r2)
        def Uin(tau):
            q=n*den.sig(g.r)*(4*np.pi/tau)**(d/2); qe=q/np.sqrt(1+(q*tau/g.U0)**2) if d!=2 else q
            return tau*(qe+np.log(-np.expm1(-qe)))+g.lap
        g.Uin=Uin
        g.par=(bd,xR,xL,p,E,f,df)
    def deg(g,l):
        if g.d==2: return 1 if l==0 else 2
        if g.d==3: return 2*l+1
    def eig(g,l,U,vec=True):
        c=l*(l+g.d-2); M=(g.A0 if l==0 else g.A1+c*g.C).copy(); M[np.diag_indices(g.K)]-=U
        if not vec: return np.linalg.eigvalsh(M),None
        e,v=np.linalg.eigh(M); return e,v

def chi_add(X,v,occ,Kab,deg):
    for k,a in enumerate(occ):
        va=v[:,a]; X+=deg*np.outer(va,va)*((v*Kab[k])@v.T)

def fermi(e,mu,tau): 
    x=np.clip((e-mu)/tau,-700,700); return 1/(1+np.exp(x))

def mixed(g,taus,U=None,verbose=False,tol=1e-9):
    K,w=g.K,g.w; sw=np.sqrt(w); U=g.Uin(taus[0]) if U is None else U.copy(); lcap=int(60+8*g.n**(1/g.d)); lcut=10**9 if g.den.kind=='gauss' else int(8+1.25*(g.n*g.d)**(1/g.d)); lm=1e-2/g.U0.max()
    def spec(U,vmin=-np.inf,vec=True):
        S=[]; l=0; acc=np.dot(w,U)
        if not np.all(np.isfinite(U)): return None
        while True:
            if l>lcap: return None
            if l>lcut: break
            e,v=g.eig(l,U,vec)
            if e[0]>45*tau and l>0: break
            acc-=tau*g.deg(l)*np.sum(np.logaddexp(0,-e/tau))
            if acc<vmin: return None
            S.append((e,v)); l+=1
        return S
    def G(S,U): return -np.inf if S is None else np.dot(w,U)-tau*sum(g.deg(l)*np.sum(np.logaddexp(0,-S[l][0]/tau)) for l in range(len(S)))
    prev=None
    for tau in taus:
        if prev is not None: U=U+g.Uin(tau)-g.Uin(prev)
        prev=tau; S=spec(U); val=G(S,U)
        for it in range(200):
            rhoz=np.zeros(K); X=np.zeros((K,K))
            for l,(e,v) in enumerate(S):
                f=fermi(e,0,tau); occ=np.where(f>1e-13)[0]; m=len(occ)
                rhoz+=g.deg(l)*(v[:,occ]**2@f[occ])
                E=e[occ][:,None]-e[None,:]; F=f[occ][:,None]-f[None,:]
                with np.errstate(all='ignore'): Kab=np.where(np.abs(E)>1e-9*tau+1e-13,-F/np.where(E==0,1,E),0)
                close=np.abs(E)<1e-4*tau; Kab=np.where(close,(f[occ]*(1-f[occ])/tau)[:,None],Kab)
                Kab[:,m:]*=2
                chi_add(X,v,occ,Kab,g.deg(l))
            grad=sw-rhoz/sw; a=1.0
            XX=X/np.outer(sw,sw); XX=0.5*(XX+XX.T)
            ew,ev=np.linalg.eigh(XX); ew=np.maximum(ew,0); cg=ev.T@grad; a=0.0
            for tr in range(40):
                step=ev@(cg/(ew+lm+1e-13*ew[-1])); dU=step/sw; dec=grad@step
                U2=U+dU; S2=spec(U2,val-1e-9*abs(val),False); v2=G(S2,U2)
                if v2>=val+1e-4*dec-1e-12*abs(val): a=1.0; break
                lm*=10
            if a==0: break
            U,S,val=U2,spec(U2),v2; lm=max(lm*0.05,1e-14*ew[-1])
            if verbose>1: print('   it',it,'lm',lm,'tr',tr,'dec',dec,'val',val,'maxerr',np.max(np.abs(grad/sw)))
            if dec<(tol if tau==taus[-1] else 1e-4)*g.P and (tau!=taus[-1] or np.sum(w*np.abs(grad/sw))<1e-7*g.n): break
            if a<1e-8: break
        ent=0; kin=0
        for l,(e,v) in enumerate(S):
            f=fermi(e,0,tau); kin+=g.deg(l)*np.sum(f*e)
            ff=f[(f>1e-300)&(f<1)]; q=1-ff; ent-=g.deg(l)*np.sum(ff*np.log(ff)+np.where(q>0,q*np.log(np.where(q>0,q,1)),0))
        T=kin+np.dot(w,U)
        if verbose: print('  tau',tau,'its',it,'T-B/P',(T+g.P-g.B)/g.P,'low',(T+g.P-tau*ent-g.B)/g.P,'dens err',np.sum(w*np.abs(grad/sw))/g.n)
    occs=[(fermi(e,0,tau),e) for (e,v) in S]
    dual=np.dot(w,U)+sum(g.deg(l)*np.sum(np.minimum(e,0)) for l,(e,v) in enumerate(S))
    assert len(S)<=lcut or S[-1][0][0]>0, 'last channel bound'
    return dict(U=U,T=T+g.P,low=dual+g.P,S=S,tau=tau,occ=occs,err=np.sum(w*np.abs(grad/sw))/g.n)

def config(g,nl,U,tol=1e-10,maxit=40,verbose=False,degs=None):
    K,w=g.K,g.w; sw=np.sqrt(w); U=U.copy()
    occ=[]
    for l,D in enumerate(nl):
        km=max([k for k in D]+[0]); o=np.zeros(km)
        for k,m in D.items(): o[:k]+=m
        occ.append(o)
    N=sum(o.sum() for o in occ); assert abs(N-g.n)<1e-9,(N,g.n)
    act=[l for l in range(len(occ)) if len(occ[l])]
    def val(U,vec=True):
        S={l:g.eig(l,U,vec) for l in act}; return S,np.dot(w,U)+sum(np.dot(occ[l],S[l][0][:len(occ[l])]) for l in act)
    S,v0=val(U); lm=1e-3/g.U0.max()
    for it in range(maxit):
        rhoz=np.zeros(K); X=np.zeros((K,K))
        for l in act:
            e,v=S[l]; o=occ[l]; m=len(o); of=np.zeros(K); of[:m]=o
            rhoz+=v[:,:m]**2@o
            E=e[:m,None]-e[None,:]; F=o[:,None]-of[None,:]
            np.fill_diagonal(E[:,:m],1.0); Kab=-F/E; Kab[:,m:]*=2; 
            chi_add(X,v,np.arange(m),Kab,1.0)
        grad=sw-rhoz/sw; XX=X/np.outer(sw,sw); XX=0.5*(XX+XX.T); ew,ev=np.linalg.eigh(XX); lam=1e-12*ew[-1]
        ew=np.maximum(ew,0); cg=ev.T@grad; ok=False
        for tr in range(40):
            step=ev@(cg/(ew+lm+1e-13*ew[-1])); dU=step/sw; dec=grad@step
            S2,v2=val(U+dU,False)
            if v2>=v0+1e-4*dec-1e-12*abs(v0): ok=True; break
            lm*=10
        dens_err=np.sum(w*np.abs(grad/sw))/g.n
        if verbose: print('     it',it,'dec',dec,'val',(v0+g.P-g.B)/g.P,'err',dens_err,'lm',lm)
        if dec<tol*g.P and dens_err<1e-7: break
        if not ok: break
        U=U+dU; S,v0=val(U); lm=max(lm*0.05,1e-14*ew[-1])
    return dict(T=v0+g.P,U=U,S=S,occ=occ,err=dens_err,it=it,dec=dec)
