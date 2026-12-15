"""A small exact witness against treating dependent residues as independent."""
from collections import Counter
from fractions import Fraction
from itertools import product


def main():
    weights = {0:Fraction(1),2:Fraction(-15),66:Fraction(1,3)}
    joint, carry, canonical = Counter(),Counter(),Counter()
    conditional = Counter()
    for r,t,s,v in product(range(-8,9),repeat=4):
        w = weights.get(r*r+t*t+s*s+v*v,0)
        if not w:continue
        x,y = r+2*t,s+2*v
        joint[x%5,y%5] += w
        carry[(x+5*y)%25] += w
        canonical[(x%5+5*y)%25] += w
        conditional[x,y%5] += w
    assert all(joint[i,j]==1 for i,j in product(range(5),repeat=2))
    assert all(canonical[i]==1 for i in range(25))
    assert carry[0]==Fraction(47,3) and carry[1]==Fraction(1,3)
    assert sum(carry.values())==25
    assert all(sum(carry[i+5*j] for j in range(5))==5 for i in range(5))
    print('joint entries',len(joint),'canonical entries',len(canonical))
    print('carrying without normalization, multiplied by 3:',
          [int(3*carry[i]) for i in range(25)])
    for t in range(2):
        print('label',t,'value',carry[t])
    print('conditional at first output 0, multiplied by 3:',
          [int(3*conditional[0,i]) for i in range(5)])
    N = 49
    assert all((int(3*carry[i])*pow(3,-1,N))%N!=1 for i in range(25))
    print('weights different from 1 modulo 49:',
          sum((int(3*carry[i])*pow(3,-1,N))%N!=1 for i in range(25)))
    print("PASS")


if __name__=='__main__':
    main()
