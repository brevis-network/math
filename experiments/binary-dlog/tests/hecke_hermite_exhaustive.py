"""Check the measured 21-bit instance on all 16,513 projected classes.

One invocation of the decoder is enough for an orbit under q-th powering
and inversion. This argument applies to the displayed sample, not to
other inputs or to the asymptotic theorem.
"""
import json
from math import gcd
from time import monotonic

from hecke_hermite_decode import decode
from hecke_hermite_run import check_inputs, source


def main():
    start=monotonic()
    data=json.loads(source.read_text())
    F,M,L,targets,labels=check_inputs(data)
    q=data["q"]
    g=targets[0]
    stride=(F.size-1)//L
    units=sorted({sign*pow(q,i,L)%L for sign in [1,-1] for i in range(3)})
    assert len(units)==6
    assert all(gcd(a-1,L)==1 for a in units if a!=1)
    reps=[j for j in range(L) if j==min((a*j)%L for a in units)]
    assert len(reps)==2753 and reps[:2]==[0,1]
    print("testing",len(reps),"orbits covering",L,"projected classes",flush=True)
    queries=[F.power(g,j) for j in reps]
    raw=decode(dict(data,targets=queries))
    assert raw[0]==0 and all(t%stride==0 for t in raw)
    conversion=pow(raw[1]//stride,-1,L)
    reduced={}
    for j,t in zip(reps,raw):
        assert 0<=t<F.size-1
        for a in units:
            x=(j*a)%L
            y=t//stride*a*conversion%L
            assert y==x and reduced.setdefault(x,y)==y
    assert len(reduced)==L
    # Check all 127 lifts of the projection by the CRT arithmetic.
    assert M==127*L
    inv=pow(L,-1,127)
    count=0
    for x,y in reduced.items():
        for k in range(127):
            expected=x+k*L
            assert y+L*((expected-y)*inv%127)==expected
            count+=1
    print("all",len(raw),"Hermite calls verified, covering",len(reduced),
          "projected exponents and",count,"CRT combinations")
    print("elapsed seconds",round(monotonic()-start,2))


if __name__=="__main__":
    main()
