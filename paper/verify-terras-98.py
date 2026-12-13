"""Independent rational guards for the 98-run skip-layer reduction (no new exhaustive residue checks).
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
assert F(q0*98,B)+127000000000000000*(q0*u3-p0*l2)<l2
assert 98*139<127000000000000000

# G_i and the dyadic telescope for Rhin
G=[F(0)]
for i in range(98):
    G.append(1+F(317,200)*G[-1])
N=74000000000000000000000
assert G[98] < 6851*10**16
f=lambda j: 6851*10**16*(7+F(133,10)*(j+2))
assert f(76)<2**76 and f(77)<2*f(76) and f(75)<N

# (P,Q,p,q,denominator cap,lower bound on X*Lambda)
Q=205632218873398596256
rows=[
 (49373105075258054570781,31150961018190238869556,
  2727782575569043909543559,1721039188200292347893905,N,F(9,10000)),
 (325919355854421968365,Q,12261796429850908150604,7736332199829210068325,5*10**20,F(209,1000)),
 (123139092617126647266,77692117359936589403,
  202780263237295321099,127940101513462006853,Q,F(802,100)),
 (43497921996957973433,27444133206411171953,
  79641170620168673833,50247984153525417450,760*10**17,F(238,10)),
 (630118245525664765,397560349370386783,
  6724555128221608268,4242721909926539673,3300*10**15,F(357))]
for U,V,p,q,cap,T in rows:
    assert U*q-p*V == 1 and cap<=V+q and q*l3-p*u2>0
    assert X*(U*l2-V*u3)>T
assert 98*X/F(9,10000)+1<2**88


R=lambda H: F(X,2**H-1)
# d<Q
assert 8+98*R(84)<F(802,100)
assert 9*720+253*G[86]<700*10**17
assert 16+98*R(76)<F(238,10)
assert 76*(G[82]+16)<3300*10**15
assert 357>98
# d>=Q
assert 7926+1707*G[86]<5*10**20
assert 3*7926+1707*G[84]<Q
assert 98*R(88)<F(1,1000)
assert 2*X/F(208,1000)+1<2**75

# Six strengthened ordinary transitions with four-block exception fallback.
seq=[75,114,176,274,430,677,1068,1707]
assert G[4]<10 and G[2]<3
assert F(117,200)*F(17,10)<1
guard_count=0
for i,H in enumerate(seq[:-2]):
    J,K=seq[i+1:i+3]
    assert H+F(117,200)*(H-7)-F(998,1000) <= J
    assert H+F(117,200)*2*H<=K
    guard_count+=sum((1585*a+7999)//2700 for a in range(1,H))
assert guard_count==229168
# Ordinary final layer reuses Case96.check1069.
assert seq[-2]<=1069
assert 1069+F(117,200)*(1069+20)<1707
assert 10*sum(seq[:6])+3*1069+1707*G[84]<Q
# The end-to-end Lean implementation uses simpler piecewise linear majorants
# instead of the sharper 70e18 alternative above.
for t in range(1,97):
    cost=min(88*G[t],7926+1707*G[max(t-12,0)])
    assert cost <= (F(1,10)+2*(t-1))*10**18
    if t<=90:
        costLow=min(88*G[t],720+253*G[max(t-4,0)])
        assert costLow <= (F(1,10)+F(84,100)*(t-1))*10**18
assert (3*F(1,10)+95*2)*10**18<Q
assert (9*F(1,10)+89*F(84,100))*10**18<760*10**17
assert 1707*G[84] < 185999999999999996793
assert 253*G[86] < 68999999999999999280
assert 2*X/F(2**75-1)+98*R(88)<F(209,1000)
print("98 analytic and charging guards passed. Six exception tables remain separate.")
