import sys
from det import *
from multiprocessing import Pool
kind,d,par,spin,out=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),sys.argv[5]
ns=[int(x) for x in sys.argv[6].split(',')]
den=Density(kind,d,None if par=='-' else float(par))
def f(n):
    try:
        g,r,b,o=run(den,n/spin,spin=spin); o['gap']=(b is not None); 
        return n,o,(None if b is None else dict(U=b[0]['U'],nl=to_nl(b[2])))
    except Exception as ex: return n,dict(n=n,error=repr(ex)),None
if __name__=='__main__':
    import pickle; res={}
    with Pool(int(sys.argv[7])) as P, open(out+'.txt','w') as fh:
        for n,o,b in P.imap_unordered(f,sorted(ns,reverse=True)):
            res[n]=(o,b)
            fh.write(' '.join(f'{k}={float(v):.6g}' for k,v in o.items() if k not in('cfg','error'))+(' '+o['error'] if 'error' in o else '')+'\n'); fh.flush()
    pickle.dump(res,open(out+'.pkl','wb'))
