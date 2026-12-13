"""Exact rational guards and complete four-length check for the conditional 97-run proof.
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
assert F(q0*97,B)+127000000000000000*(q0*u3-p0*l2)<l2
assert 97*139<127000000000000000

# G_i and the dyadic telescope for Rhin
G=[F(0)]
for i in range(97):
    G.append(1+F(317,200)*G[-1])
N=46000000000000000000000
f=lambda j: G[97]*(7+F(133,10)*(j+2))
assert f(76)<2**76 and f(77)<2*f(76) and f(75)<N

# (P,Q,p,q,denominator cap,lower bound on X*Lambda)
Q=205632218873398596256
rows=[
 (49373105075258054570781,31150961018190238869556,
  2727782575569043909543559,1721039188200292347893905,N,F(9,10000)),
 (325919355854421968365,Q,12261796429850908150604,7736332199829210068325,3*10**20,F(209,1000)),
 (123139092617126647266,77692117359936589403,
  202780263237295321099,127940101513462006853,Q,F(802,100)),
 (43497921996957973433,27444133206411171953,
  79641170620168673833,50247984153525417450,760*10**17,F(238,10)),
 (630118245525664765,397560349370386783,
  6724555128221608268,4242721909926539673,3300*10**15,F(357))]
for U,V,p,q,cap,T in rows:
    assert U*q-p*V == 1 and cap<=V+q and q*l3-p*u2>0
    assert X*(U*l2-V*u3)>T
assert 97*X/F(9,10000)+1<2**88

# Case d<Q: the additional first-pair peel in each restart is essential.
R=lambda H: F(X,2**H-1)
assert 8+97*R(84)<F(802,100)
# The Lean route uses three bounds to prove an affine cost per segment
# d + 750e15 <= 850e15 * t instead of the sharper 66e18 bound.
assert 88*G[73]<10**17
assert 88*G[88]<61*10**18
assert 264+152*G[87]<66*10**18
for t in range(1,90):
    cost = 10**17 if t<=73 else (61*10**18 if t<=88 else 66*10**18)
    assert cost+750*10**15<=850*10**15*t
assert 850*10**15*97-750*10**15*9 < 760*10**17
assert 15+97*R(76)<F(238,10)
assert 76*(G[82]+15)<3300*10**15
assert 357>97


assert 7926 + 1707*G[85]<3*10**20<2*Q
assert 2*7926+1707*G[84]<Q
assert 7926+1707*G[84] < 186*10**18
assert 7926+1707*G[82] < 74*10**18
assert 152*G[4] < 2000
assert 186*10**18+2000 < Q and 2*74*10**18 < Q
for i in range(1,97):
    assert max(i-12,0)+max(97-i-12,0)<=84
    if i>=3: assert max(i-12,0)+max(97-i-10,0)<=84
assert 96*R(88)<F(1,1000)
assert X/F(208,1000)+1<2**74
P=325919355854421968365
lo=P*l2-Q*u3
hi=P*u2-Q*l3
assert F(209,1000)<X*lo<X*hi<F(210,1000)
assert Q*F(1001,1000)/X<l2 and 3*10**20*hi<l2
assert gcd(P,Q)==1
C=11235001691093021257301
assert C*hi<1<(C+1)*lo
E=2**152-1
# Convert the two linear inequalities for w to |C*w-n|<6.
# (1/(C+1)-94/E)*n < w; (1-1/C-1/E)*(n+w)<n.
assert 1-F(1,C)-F(1,E)>0
assert (F(1,C)+F(1,E))*(2**74+2)<2
assert (C+1)*F(94,E)*2**74+2<6
assert C*F(2**74+2,E)+2<6
assert 94*2**74/(lo*E)+2<6
assert (2**74+2)/(lo*E)+2<3
assert 74+F(117,200)*25-1+F(1,1000)<88
assert 74+F(117,200)*73-29+F(1,1000)<88
assert F(317,200)*96-1+F(1,1000)<152
assert 74+F(117,200)*108-42+F(2,1000)<96
assert F(1)+F(2**74,2**88-1)+F(2**74+2,2**88)<2
assert 97*139 < 127000000000000000
print("97 guards: exact log brackets, restart & splice caps, and pinning error passed.")

# The six weighted two-rise lemmas are supplied by the 96 Lean proof.
# This straight-line check also covers the unpruned outer domain.  Use the
# nearest multiple directly, not the incremental modular JS cross-check.
def sweep(prune):
    pair_count=group_count=trials=0
    num,den=10**50,1
    witness=None
    for a in range(26,74):
        for b in range(1,29):
            if prune and 585*a+1<=14000+1000*b: continue
            pair_count+=1
            for c in range(1,109+(17*b)//10-a):
                D=3**(a+c)
                M=2**a*D
                counted=False
                for f in range(1,42):
                    if prune and 585*(a+c)+2<=22000+1000*(b+f): continue
                    if not counted:
                        counted=True
                        group_count+=1
                    trials+=1
                    N=C*(D+(2**b-1)*2**a*3**c+(2**f-1)*2**(a+b+c))+D
                    nearest=(2*N+M)//(2*M)
                    dist=abs(N-nearest*M)
                    assert dist>=6*D, (a,b,c,f,N,M,dist,D)
                    if dist*den<num*D:
                        num,den=dist,D
                        witness=(a,b,c,f)
    print('prune=',prune,'pairs/triples/quads=',pair_count,group_count,trials)
    print('minimum distance:',num,'/',den,'at',witness)
    return pair_count,group_count,trials,witness
assert sweep(True)==(694,43855,959276,(29,1,48,10))
assert sweep(False)==(1344,111120,4555920,(26,20,71,15))
print("PASS: all 97-run guards, no four-length modular witness.")
