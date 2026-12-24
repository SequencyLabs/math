from rad import *
from numpy.polynomial import legendre as L
def exact(g,S,occ,m=30):
    den,d,n=g.den,g.d,g.n; bd,xR,xL,p,E,f,df=g.par; x,w=np.polynomial.legendre.leggauss(m)
    if den.kind=='gauss': tb=list(bd)+[bd[-1]+0.4*k for k in range(1,9)]
    else:
        e=np.pi/2-bd[-1]; tb=list(bd)+[np.pi/2-e*q for q in (0.6,0.3,0.1,0.02,0.002,0.0002,1e-6,1e-9)]
    tb=np.array(tb); ne=len(tb)-1; xx=(x+1)/2
    V=np.array([L.legval(x,np.eye(m)[k]) for k in range(m)])
    chans=[l for l in S]; orb=[]
    for l in chans: orb+= [(l,j,o) for j,o in enumerate(occ[l]) if o>0]
    ls=np.array([o[0] for o in orb]); dg=np.array([o[2] for o in orb]); cent=ls*(ls+d-2)
    G=np.array([S[l][1][:,j]*g.s for (l,j,o) in orb])*np.sqrt(1.0)
    def ev(e,y):
        H=tb[e+1]-tb[e]
        if e>=E: return np.repeat(G[:,-1:],len(y),1),np.zeros((len(G),len(y)))
        if e==0:
            A=np.zeros((len(G),len(y))); B=A.copy(); z=ls==0
            I0,D0=interp(xR,y); I1,D1=interp(np.append(0,xR),y)
            A[z]=G[z][:,:p]@I0.T; B[z]=G[z][:,:p]@D0.T/H; A[~z]=G[~z][:,:p]@I1[:,1:].T; B[~z]=G[~z][:,:p]@D1[:,1:].T/H
            return A,B
        I,D=interp(xL,y); N=G[:,e*p-1:e*p+p]; return N@I.T,N@D.T/H
    norm=n/den.mass
    def dm(t): r=f(t); return norm*df(t)*den.S*r**(d-1)*den.sig(r)
    t=np.array([tb[e]+(tb[e+1]-tb[e])*xx for e in range(ne)]); W=np.array([(tb[e+1]-tb[e])*w/2 for e in range(ne)])
    A=np.zeros((ne,len(G),m)); B=A.copy()
    for e in range(ne): A[e],B[e]=ev(e,xx)
    wt=W*dm(t); print_mass=wt.sum()
    C=np.eye(len(G))
    for l in set(ls):
        ix=np.where(ls==l)[0]; O=np.einsum('eaq,ebq,eq->ab',A[:,ix],A[:,ix],wt); ew,evv=np.linalg.eigh(O); C[np.ix_(ix,ix)]=evv@np.diag(ew**-0.5)@evv.T
        Lc=np.linalg.cholesky(O); C[np.ix_(ix,ix)]=np.linalg.inv(Lc)
    G[:]=C@G; A=np.einsum('ab,ebq->eaq',C,A); B=np.einsum('ab,ebq->eaq',C,B)
    D=np.einsum('a,eaq->eq',dg,A**2); hq=D*dm(t)
    co=[L.legfit(x,hq[e]*(tb[e+1]-tb[e])/2,m-1) if False else (hq[e]*(tb[e+1]-tb[e])/2*w)@V.T*(2*np.arange(m)+1)/2 for e in range(ne)]
    IC=[L.legint(c,lbnd=-1) for c in co]; tot=np.array([L.legval(1.0,c) for c in IC])
    hr=dm(t); cr=[(hr[e]*(tb[e+1]-tb[e])/2*w)@V.T*(2*np.arange(m)+1)/2 for e in range(ne)]
    IR=[L.legint(c,lbnd=-1) for c in cr]; totr=np.array([L.legval(1.0,c) for c in IR])
    lo=np.concatenate([[0],np.cumsum(tot)]); lor=np.concatenate([[0],np.cumsum(totr)])
    hi=np.concatenate([np.cumsum(tot[::-1])[::-1],[0]]); hir=np.concatenate([np.cumsum(totr[::-1])[::-1],[0]])
    half=lor[-1]/2
    def locate(inner,outer,tot,lo,hi,IC,co):
        F=np.zeros(len(inner)); el=np.zeros(len(inner),int)
        for q in range(len(inner)):
            useout=inner[q]>half
            if useout: k=max(0,min(ne-1,int(np.sum(hi>outer[q]))-1))
            else: k=max(0,min(ne-1,int(np.sum(lo<=inner[q]))-1))
            target=(tot[k]-(outer[q]-hi[k+1])) if useout else inner[q]-lo[k]
            a,b=-1.0,1.0; z=0.0
            for it in range(200):
                val=L.legval(z,IC[k])-target
                if val>0: b=z
                else: a=z
                der=L.legval(z,co[k]); zn=z-val/der if der>0 else 0.5*(a+b)
                if not(a<zn<b): zn=0.5*(a+b)
                if abs(zn-z)<1e-15: z=zn; break
                z=zn
            el[q]=k; F[q]=z
        return el,F
    def integrand(k,y,tF,tq):
        a0,b0=ev(k,y); D0=dg@a0**2; Dp=2*dg@(a0*b0); v=a0/np.sqrt(D0); vp=b0/np.sqrt(D0)-0.5*a0*Dp/D0**1.5
        Fp=dm(tq)/(D0*dm(tF)); r=f(tq); return v,Fp,dm(tq)*(dg@((vp*Fp/df(tq))**2)+(dg*cent)@v**2/r**2)
    kin=0.; kin2=0.; maxdisp=0; ov=np.zeros((len(G),len(G)))
    for e in range(ne):
        Mr=L.legval(x,IR[e]); inner=lor[e]+Mr; outer=hir[e+1]+(totr[e]-Mr)
        el,F=locate(inner,outer,tot,lo,hi,IC,co)
        for k in set(el):
            q=np.where(el==k)[0]; y=(F[q]+1)/2; tF=tb[k]+(tb[k+1]-tb[k])*y; tq=t[e][q]
            v,Fp,ig=integrand(k,y,tF,tq); kin+=np.sum(W[e][q]*ig)
            ov+=(v*(W[e][q]*dm(tq)))@v.T; maxdisp=max(maxdisp,np.max(np.abs(tF-tq)))
        Ms=L.legval(x,IC[e]); inner=lo[e]+Ms; outer=hi[e+1]+(tot[e]-Ms)
        el,R=locate(inner,outer,totr,lor,hir,IR,cr)
        tq=np.array([tb[k]+(tb[k+1]-tb[k])*(z+1)/2 for k,z in zip(el,R)])
        v,Fp,ig=integrand(e,xx,t[e],tq); kin2+=np.sum(W[e]*ig/Fp)
    ov[ls[:,None]!=ls[None,:]]=0; orth=np.max(np.abs(ov-np.eye(len(G))))
    return dict(orth=orth,T=max(kin,kin2)+g.P,two=abs(kin-kin2)/g.P,mass=wt.sum()/n,disp=maxdisp,L1=np.sum(wt*np.abs(D-1))/n)
