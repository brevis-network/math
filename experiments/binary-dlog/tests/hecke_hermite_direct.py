"""Direct call into notes/verify_hermite_short.py using a quadratic norm.

The q^3-power conjugate of alpha is C/alpha. This turns 68 samples for
degree 6 into 34 for degree 3 with an unknown common multiplier. The
unmodified Sage implementation is slower than the C++ version.
Run: sage -python tests/hecke_hermite_direct.py
"""
import json
from pathlib import Path
import sys
from time import monotonic

from sage.all import GF

from hecke_hermite_run import reconstruct, source
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"notes"))
from verify_hermite_short import recover


def direct(data,verbose=False):
    F=GF(2**42,"a")
    q=data["q"]
    alpha=F.from_integer(data["alpha"])
    C=F.from_integer(data["curveB"])**64
    assert alpha**(q**3)==C/alpha
    b=alpha+C/alpha
    assert b**(q**3)==b and b**q!=b
    label={}
    for x,c in zip(data["zs"],data["labels"]):
        z=F.from_integer(x)
        assert label.setdefault(z+C/z,c)==c
    assert len(label)==34
    results=[]
    for index,target in enumerate(data["targets"]):
        w=F.from_integer(target)
        samples=[w**(127*(v-data["label0"])) for v in label.values()]
        for scale in [1,-1,3,-3,5,-5]:
            start=monotonic()
            try:
                candidate,multiplier,degree,drops,digits=recover(
                    q,3,8,1/b,list(label),[y**scale for y in samples])
            except AssertionError:
                continue
            if candidate%127 or multiplier!=b**candidate:
                continue
            exponent=127*(candidate//127*pow(scale,-1,data["m"])%data["m"])
            if not all((b+y)**exponent==r for y,r in zip(label,samples)):
                continue
            results.append((q**3+1)*exponent)
            if verbose:
                print("target",index,"scale",scale,"degree",degree,
                      "drops",drops,"digits",digits,"exponent",exponent,
                      "seconds",round(monotonic()-start,2),flush=True)
            break
        else:
            raise AssertionError("no verified exponent in the reduced test")
    return results


if __name__=="__main__":
    data=json.loads(source.read_text())
    # Take the base and a target with no prescribed logarithm.
    data["targets"]=[data["targets"][0],data["targets"][14]]
    result=reconstruct(data,verbose=True,decoder=direct)
    print("independent complete logarithms",result["logs"])
