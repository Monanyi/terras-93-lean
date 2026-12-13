"""Independent rational guards for the 95-run exclusion via five two-run caps.
Python 3, standard library. Imports no orbit data; see accompanying proof.
"""
from fractions import Fraction as F
from math import gcd

X = 2358909599867980429759
B = 28*10**18
record_peak = 494114680693632162318569565806744468898092
n = peak = X
for _ in range(1027):
    n = (3*n+1)//2 if n % 2 else n//2
    peak = max(peak,n)
assert n == 1 and peak == record_peak and peak+1 < 2**139

# log((v+1)/(v-1)) = 2 atanh(1/v); rational geometric remainder
def logbounds(v,m=160):
    S = sum(F(2,(2*i+1)*v**(2*i+1)) for i in range(m))
    return S, S + F(2*v*v,(2*m+1)*v**(2*m+1)*(v*v-1))
l2,u2=logbounds(3)
l3,u3=logbounds(2)
assert l2>F(69,100) and u3<F(317,200)*l2

# A small seed would simultaneously require enormous d and bounded d.
p0,q0=9881527843552324,6234549927241963
assert q0*l3>p0*u2
assert F(q0*95,B)+127000000000000000*(q0*u3-p0*l2)<l2
assert 95*139<127000000000000000

# G_i and the dyadic telescope for Rhin
G=[F(0)]
for i in range(95):
    G.append(1+F(317,200)*G[-1])
N=18000000000000000000000
f=lambda j: G[95]*(7+F(133,10)*(j+2))
assert f(74)<2**74 and f(75)<2*f(74) and f(73)<N

# (P,Q,p,q,denominator cap,lower bound on X*Lambda)
Q=205632218873398596256
rows=[
 (49373105075258054570781,31150961018190238869556,
  2727782575569043909543559,1721039188200292347893905,N,F(9,10000)),
 (123139092617126647266,77692117359936589403,
  202780263237295321099,127940101513462006853,Q,F(802,100)),
 (43497921996957973433,27444133206411171953,
  79641170620168673833,50247984153525417450,540*10**17,F(238,10)),
 (630118245525664765,397560349370386783,
  6724555128221608268,4242721909926539673,1400*10**15,F(357))]
for U,V,p,q,cap,T in rows:
    assert U*q-p*V == 1 and cap<=V+q and q*l3-p*u2>0
    assert X*(U*l2-V*u3)>T
assert 95*X/F(9,10000)+1<2**88

# Force d<Q without endpoint cancellation
R=lambda H: F(X,2**H-1)
assert 7+95*R(78)<F(802,100)
assert 78*(G[88]+7)<540*10**17
assert 15+95*R(76)<F(238,10)
assert 76*(G[80]+15)<1400*10**15
assert 357>95

# Five elementary two-run caps. For (a,b) the tested residue excludes
# c>=H+21-a, where 1^a 0^b 1^c is the actual shortcut parity segment.
def pair_bound(H):
    checks=0
    for a in range(1,H):
        A=3**a
        M=2**(H-a)-1
        C=H+21-a
        b=1
        # If the magnitude guard fails, all higher b fail it too.
        while A*M-1 >= 2**b*(2**C-1):
            m=2**(b+C)
            inv=pow(A,-1,m)
            assert inv*A % m==1
            u=((1-2**b)*inv)%m
            assert u>M
            checks+=1
            b+=1
    return checks
height=88
used=0
for next_h,expected in [(152,4330),(253,15076),(413,45242),(667,126122),(1069,337852)]:
    checks=pair_bound(height)
    assert checks==expected
    cap=height+20
    assert height+F(117,200)*cap<next_h
    used+=cap
    print(height,cap,checks)
    height=next_h
assert used==1673
assert 88*G[9]<Q and used+height*G[85]<Q
print("PASS: record witness, 4 log brackets, all 95-run guards; 528622 pair residues excluded.")
