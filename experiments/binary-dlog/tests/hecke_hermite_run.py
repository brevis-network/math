"""Run the Hermite and CRT stages of the q=128 proper-subgroup example.

Run 'python3 tests/hecke_hermite_run.py'. Add '--rebuild' to reconstruct
the Hecke input with SageMath and '--verbose' for Hermite diagnostics.
This stage reads only the sample file, never the sample construction code.
"""
import argparse
import json
from math import gcd
import os
from pathlib import Path
import subprocess

from hecke_hermite_decode import decode

folder=Path(__file__).resolve().parent
source=folder/"hecke_hermite_input.json"


class BinaryField:
    """Elementary field arithmetic independent of the decoder's C++ code."""
    def __init__(self,polynomial):
        self.polynomial=polynomial
        self.size=1<<(polynomial.bit_length()-1)

    def mul(self,a,b):
        t=0
        while b:
            if b&1:
                t^=a
            a<<=1
            if a>=self.size:
                a^=self.polynomial
            b>>=1
        return t

    def power(self,a,n):
        if n<0:
            n%=self.size-1
        r=1
        while n:
            if n&1:
                r=self.mul(r,a)
            a=self.mul(a,a)
            n>>=1
        return r


def check_inputs(data):
    F=BinaryField(data["modulus"])
    q,d,L=data["q"],data["d"],data["m"]
    alpha=data["alpha"]
    zs=data["zs"]
    labels=[(c-data["label0"])%L for c in data["labels"]]
    assert (q,d,L,F.size)==(128,6,16513,1<<42)
    assert len(zs)==len(set(zs))==len(labels)==68
    assert all(z and F.power(z,q)==z for z in zs)
    assert len({F.power(alpha,q**i) for i in range(d)})==d
    assert gcd(L,*labels)==1
    B=data["curveB"]
    def trace(a):
        t=0
        for _ in range(7):
            t^=a
            a=F.mul(a,a)
        return t
    C=F.power(B,64)
    assert all(trace(z^F.mul(C,F.power(z,-1)))==1 for z in zs)
    N=F.size-1
    M=(1<<21)-1
    assert M==L*127 and N%L==0
    targets=data["targets"]
    assert all(t and F.power(t,M)==1 for t in targets)
    g=targets[0]
    assert all(F.power(g,M//p)!=1 for p in [7,127,337])
    return F,M,L,targets,labels


def reconstruct(data,verbose=False,decoder=decode):
    F,M,L,targets,labels=check_inputs(data)
    g=targets[0]
    stride=(F.size-1)//L
    q0=M//L
    raw=decoder(data,verbose=verbose)
    assert len(raw)==len(targets)
    beta=F.power(data["alpha"],-1)
    factors=[1^F.mul(beta,z) for z in data["zs"]]
    for w,t in zip(targets,raw):
        assert 0<=t<F.size-1 and t%stride==0
        assert all(F.power(f,t)==F.power(w,q0*c) for f,c in zip(factors,labels))
    big=[t//stride for t in raw]
    unit=pow(big[0],-1,L)
    # The only brute-force logarithm here is in the subgroup of order 127.
    table={F.power(g,L*i):i for i in range(q0)}
    assert len(table)==q0
    logs=[]
    for w,x in zip(targets,big):
        i=x*unit%L
        j=table[F.power(w,L)]
        result=i+L*((j-i)*pow(L,-1,q0)%q0)
        assert 0<=result<M and F.power(g,result)==w
        logs.append(result)
    # Also use every element as the base, including non-generators.
    solvable=impossible=0
    for base,a in zip(targets,logs):
        h=gcd(a,M)
        order=M//h
        assert F.power(base,order)==1
        for w,b in zip(targets,logs):
            if b%h:
                assert F.power(w,order)!=1
                impossible+=1
            else:
                ans=(b//h)*pow(a//h,-1,order)%order if order>1 else 0
                assert 0<=ans<order and F.power(base,ans)==w
                solvable+=1
    return dict(raw=raw,reduced=big,logs=logs,solvable=solvable,impossible=impossible)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild",action="store_true")
    parser.add_argument("--verbose",action="store_true")
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    if args.rebuild:
        env=dict(os.environ,OPENBLAS_NUM_THREADS="4",OMP_NUM_THREADS="4")
        subprocess.run(["sage","-python",str(folder/"hecke_hermite_build.py")],
                       env=env,check=True)
    data=json.loads(source.read_text())
    result=reconstruct(data,args.verbose)
    print("Hermite exponents divided by (2^42-1)/16513",result["reduced"])
    print("verified complete logarithms modulo 2^21-1",result["logs"])
    print("all ordered pairs:",result["solvable"],"least logarithms,",
          result["impossible"],"verified non-membership witnesses")
    if args.save:
        (folder/"hecke_hermite_results.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main()
