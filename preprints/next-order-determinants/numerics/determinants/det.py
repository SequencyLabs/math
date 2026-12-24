from rad import *
from transport import exact
import itertools, time, sys, json
def solve_mixed(den,n,E,p,verbose=0,fine=1.0,tail=None):
    if tail is None: tail=1e-9 if den.kind=='gauss' else 1e-4
    g=Grid(den,n,E=E,p=p,tail=tail); om=g.U0.max()/max(1.5,n**(1/g.d))
    taus=[om*x*fine for x in (0.15,0.05,0.015,0.004,0.0015,0.0006,0.00025)]
    r=mixed(g,taus,verbose=verbose); return g,r
def model(g,r,win,spin=1):
    U,S=r['U'],r['S']; K,w=g.K,g.w; sw=np.sqrt(w); tau=r['tau']
    X=np.zeros((K,K)); st=[]
    for l,(e,v) in enumerate(S):
        f=fermi(e,0,tau); occ=np.where(f>1e-13)[0]; m=len(occ); q=g.deg(l)
        if m:
            Ee=e[occ][:,None]-e[None,:]; F=f[occ][:,None]-f[None,:]
            for k,a in enumerate(occ): Ee[k,a]=1
            Kab=-F/Ee
            for k,a in enumerate(occ): Kab[k,a]=0
            Kab[:,m:]*=2; chi_add(X,v,occ,Kab,q)
        for j in range(min(K,len(e))):
            if e[j]<5*g.U0.max() and j<m+3: st.append((l,j,e[j],f[j],v[:,j]**2/sw))
    XX=X/np.outer(sw,sw); XX=0.5*(XX+XX.T); ew,ev=np.linalg.eigh(XX)
    good=ew>1e-9*ew[-1]; inv=(ev[:,good]/ew[good])@ev[:,good].T
    st.sort(key=lambda s:abs(s[2])); near=st[:win]; far=st[win:]
    return near,far,inv
def candidates(g,near,far,inv,spin=1,keep=8):
    d=g.d; n=g.n
    grp=[];
    for (l,j,e,f,nn) in near:
        if d==3: q,mult=2*l+1,spin
        else: q,mult=1,(1 if l==0 else 2)*spin
        grp.append((q,mult))
    tot=spin*n; base=0; dfar=0
    for (l,j,e,f,nn) in far:
        base+=(spin*g.deg(l) if e<0 else 0)
    target=tot-base; 
    grids=np.meshgrid(*[np.arange(m+1) for (_,m) in grp],indexing='ij'); Xc=np.stack([a.ravel() for a in grids],1)
    qv=np.array([q for q,_ in grp]); keepi=np.where(Xc@qv==round(target))[0]; Xc=Xc[keepi]
    if len(Xc)==0: return []
    dn=np.array([nn for (_,_,_,_,nn) in near]); M=dn@inv@dn.T; e=np.array([s[2] for s in near]); f=np.array([s[3]*spin*g.deg(s[0]) for s in near])
    D=(Xc*qv-f)/spin; E=D@e+0.5*np.einsum('ij,jk,ik->i',D,M,D)
    ok=np.ones(len(Xc),bool); idx={(s[0],s[1]):k for k,s in enumerate(near)}
    for (l,j),k in idx.items():
        if (l,j+1) in idx: ok&=Xc[:,k]>=Xc[:,idx[(l,j+1)]]
        else:
            pass
    farocc={(s[0],s[1]):(s[2]<0) for s in far}
    for (l,j),k in idx.items():
        if (l,j-1) in farocc and not farocc[(l,j-1)]: ok&=Xc[:,k]==0
        if (l,j+1) in farocc and farocc[(l,j+1)]: ok&=Xc[:,k]==grp[k][1]
    E=np.where(ok,E,np.inf); o=np.argsort(E)[:keep]
    out=[]
    for i in o:
        if not np.isfinite(E[i]): continue
        occ={}
        for k,s in enumerate(near): occ[(s[0],s[1])]=Xc[i,k]*qv[k]/spin
        for s in far:
            if s[2]<0: occ[(s[0],s[1])]=g.deg(s[0])
        out.append((E[i],occ))
    return out
def cand_ls(g,near,far,inv,spin=1,keep=8,starts=400,seed=0):
    rng=np.random.default_rng(seed); n=g.n
    mult=np.array([(1 if s[0]==0 else 2)*spin for s in near]); base=sum(spin*g.deg(s[0]) for s in far if s[2]<0)
    target=int(round(spin*n-base)); f=np.array([s[3]*spin*g.deg(s[0]) for s in near]); e=np.array([s[2] for s in near])
    dn=np.array([s[4] for s in near]); M=dn@inv@dn.T/spin**2; e=e/spin; k=len(near); found={}
    for t in range(starts):
        x=np.floor(f+rng.random(k)).astype(int); x=np.clip(x,0,mult)
        while x.sum()!=target:
            if x.sum()<target: c=np.where(x<mult)[0]; x[rng.choice(c)]+=1
            else: c=np.where(x>0)[0]; x[rng.choice(c)]-=1
        while True:
            D=x-f; gr=e+M@D; dg=np.diag(M)
            G=gr[None,:]-gr[:,None]+0.5*(dg[None,:]+dg[:,None])-M; G[x<=0,:]=np.inf; G[:,x>=mult]=np.inf; np.fill_diagonal(G,np.inf)
            i=np.argmin(G); 
            if G.flat[i]>-1e-12*g.P: break
            a,b=divmod(i,k); x[a]-=1; x[b]+=1
        D=x-f; found[tuple(x)]=D@e+0.5*D@M@D
    out=[]
    idx={(s[0],s[1]):i for i,s in enumerate(near)}; farocc={(s[0],s[1]):(s[2]<0) for s in far}
    for x,E in sorted(found.items(),key=lambda t:t[1]):
        ok=True
        for (l,j),i in idx.items():
            if (l,j+1) in idx and x[i]<x[idx[(l,j+1)]]: ok=False
            if farocc.get((l,j-1))==False and x[i]>0: ok=False
            if farocc.get((l,j+1))==True and x[i]<mult[i]: ok=False
        if not ok: continue
        occ={(s[0],s[1]):x[i]/spin for i,s in enumerate(near)}
        for s in far:
            if s[2]<0: occ[(s[0],s[1])]=g.deg(s[0])
        out.append((E,occ))
        if len(out)>=keep: break
    return out
def to_nl(occ):
    L=max(l for (l,j),o in occ.items() if o>0); nl=[]
    for l in range(L+1):
        a=[occ.get((l,j),0) for j in range(100)]; k=len([x for x in a if x>0]); D={}
        for j in range(k):
            m=a[j]-a[j+1]
            if m>0: D[j+1]=m
        nl.append(D)
    return nl
def run(den,n,E=None,p=12,win=None,spin=1,keep=6,fine=1.0,verbose=0,ntot=None,tail=None):
    if E is None: E=int(8+1.2*n**(1/den.d))
    t=time.time(); g,r=solve_mixed(den,n,E,p,verbose,fine,tail)
    if win is None: win={(3,1):18,(3,2):11,(2,1):int(10+3*n**.5),(2,2):int(10+3*n**.5)}[(den.d,spin)]
    near,far,inv=model(g,r,win,spin); c=(candidates if den.d==3 else cand_ls)(g,near,far,inv,spin,keep); best=None
    for em,occ in c:
        s=config(g,to_nl(occ),r['U'])
        x=exact(g,s['S'],s['occ']); s['Tdual']=s['T']; how=0
        if x['two']>1e-5 or s['err']>1e-6:
            occl=s['occ']; S0={l:g.eig(l,r['U']) for l in s['S']}; x2=exact(g,S0,occl)
            if x2['T']<x['T']: x=x2; how=1
            U5=0.5*(r['U']+s['U']); S0={l:g.eig(l,U5) for l in s['S']}; x2=exact(g,S0,occl)
            if x2['T']<x['T']: x=x2; how=2
        s['T']=x['T']; s['x']=x; x['how']=how
        if best is None or s['T']<best[0]['T']: best=(s,em/g.P,occ)
    out=dict(n=round(n*spin),K=g.K,low=(r['low']-g.B)/g.P,up=(r['T']-g.B)/g.P,merr=r['err'],time=time.time()-t)
    if best: out.update(TS=(best[0]['T']-g.B)/g.P,D=(best[0]['T']-r['low'])/g.P,model=best[1],derr=best[0]['err'],dec=best[0]['dec'],TSdual=(best[0]['Tdual']-g.B)/g.P,L1=best[0]['x']['L1'],disp=best[0]['x']['disp'],orth=best[0]['x']['orth'],two=best[0]['x']['two'],how=best[0]['x']['how'],cfg=[dict(x) for x in to_nl(best[2])])
    return g,r,best,out
if __name__=='__main__':
    den=Density('gauss',3)
    for n in [1,2,3,4,5,6,7,8,9,10,14,20,35,50]:
        g,r,b,o=run(den,n); print({k:(round(v,6) if isinstance(v,float) and k not in('derr','dec','merr') else v) for k,v in o.items()},flush=True)
