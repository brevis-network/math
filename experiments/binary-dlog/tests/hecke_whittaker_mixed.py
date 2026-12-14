"""Exact unit-minor certificate over (Z / (q^2+q+1)), q=128.

The composite modulus has a repeated prime. The equation solver only
uses gcd and modular inversion. The independent final field check tests
the order by factoring the small modulus after the extraction is over.
Run: OPENBLAS_NUM_THREADS=4 sage -python tests/hecke_whittaker_mixed.py
"""
from math import gcd
import numpy as np
from sage.all import set_random_seed

from hecke_whittaker_power import config, incidence, log
from hecke_whittaker_subgroup import quotient, verify


def extract(width,di,rows,modulus):
    """Try a rectangular subsystem and certify an invertible maximal minor.

    The method raises if unit pivots happen to be unavailable or the
    chosen normalization fails. It is a certificate for this example.
    """
    n=width-1
    # Every dot product of reduced entries is an exact binary64 integer.
    assert n*(modulus-1)**2 + modulus < 2**53
    def red(a):
        return (a.astype(np.int64)%modulus).astype(np.float64)
    def pivots(A):
        m,k=A.shape
        if k==1:
            i=next(i for i,z in enumerate(A[:,0]) if gcd(int(z),modulus)==1)
            return np.array([i]),np.array([[float(pow(int(A[i,0]),-1,modulus))]])
        # Invert the leading block, then the Schur complement.
        b=k//2
        I,B=pivots(A[:,:b])
        mask=np.ones(m,dtype=bool)
        mask[I]=False
        left=np.flatnonzero(mask)
        U=red(B@A[I,b:])
        S=red(A[left,b:]-A[left,:b]@U)
        J,C=pivots(S)
        J=left[J]
        D=red(C@red(A[J,:b]@B))
        out=np.empty((k,k),dtype=np.float64)
        out[:b,:b]=red(B+U@D)
        out[:b,b:]=red(-(U@C))
        out[b:,:b]=red(-D)
        out[b:,b:]=C
        return np.concatenate([I,J]),out

    # Try the coordinate d_O=1. The solution and the minor will both
    # be checked, so success does not require an a priori unit theorem.
    fixed=di[0]
    assert fixed==0
    # Conjugate line sections often give identical equations. Deduplicate
    # before selecting pivot rows, then recheck the original list below.
    sample=list({tuple(sorted(row.items())):row for row in rows}.values())
    m=len(sample)
    assert m>=n
    A=np.zeros((m,n),dtype=np.float64)
    rhs=np.zeros(m,dtype=np.float64)
    for i,row in enumerate(sample):
        for j,c in row.items():
            if j==fixed:
                rhs[i]=(-c)%modulus
            else:
                A[i,j-1]=c%modulus
    log("attempting a unit minor of order",n,"from",m,"rows over modulus",modulus)
    I,B=pivots(A)
    log("checking the inverse and the entire row list")
    assert len(set(I))==n
    # Certify the inverse independently, with smaller blocks for memory.
    for i in range(0,n,256):
        block=red(A[I[i:i+256],:]@B)
        block[np.arange(len(block)),i+np.arange(len(block))]-=1
        assert not block.any()
    sol=[1]+list(map(int,red(B@rhs[I])))
    assert all(sum(sol[j]*c for j,c in row.items())%modulus==0 for row in rows)
    delta=[sol[i] for i in di]
    log("verified a free rank-one kernel. First ten derivatives",delta[:10])
    return delta


if __name__=="__main__":
    set_random_seed(5541)
    cfg=config()
    q=cfg[0]
    modulus=q*q+q+1
    u=q*q
    assert (u*u-q)%modulus==0 and (u*u+u+1)%modulus==0
    cfg=cfg[:2]+(u,)+cfg[3:]
    cfg1,phi,image=quotient(cfg)
    delta=extract(*incidence(cfg1,modulus),modulus)
    verify(cfg,cfg1,phi,image,delta,modulus)
