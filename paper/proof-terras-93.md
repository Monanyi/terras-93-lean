# A 93-run bound for Terras's first-coefficient-crossing conjecture

**Research draft, 13 December 2026.** Not peer-reviewed. The result below concerns finite first coefficient crossings, not the full Terras or Collatz conjecture. The externally computed inputs are stated explicitly.

## Result and notation

Let T be the shortcut Collatz map, T(x)=x/2 for even x and T(x)=(3x+1)/2 for odd x. Write x_i=T^i(n) for n≥2, and let d_i count the odd inputs in the first i steps. A *first coefficient crossing* is the least k≥1 with 3^d_k<2^k, when such a k exists. An odd run is a maximal consecutive string of odd inputs. Write d=d_k, s for the number of odd runs, and a_1,…,a_s for the values at the starts of the runs.

**Proposition.** If a first coefficient crossing exists and has at most 93 odd runs, then T^k(n)<n. In particular a counterexample to equality of these two finite stopping times has at least 94 odd runs.

## 1. Basic inequalities and the two verified inputs

Suppose T^k(n)≥n and put Λ=k ln 2−d ln 3>0. Every proper-prefix value is ≥n, since its affine map has slope at least 1 and nonnegative constant. The first crossing starts odd (an even start drops immediately) and the last step is even: the slope increases on an odd step. Thus k=ceil(d log₂3)≤2d, and the odd runs are complete.

Across an odd run of length l starting at a, the state plus one is multiplied by (3/2)^l; equivalently the run multiplies the state by (3/2)^l[1+(1−(2/3)^l)/a]. With the even steps this gives
    Λ ≤ Λ+ln(T^k(n)/n) < Σ_{i=1}^s 1/a_i.
In particular Λ<s/n. Also 2^l divides a+1.

We use two previously published computational results. First, Rozier–Terracol verified the coefficient stopping time conjecture for n≤B=28·10^18. Second, Bařina, §6, explicitly identifies X=2358909599867980429759 as a path record, i.e. its peak is strictly larger than the peak from every smaller start. The supplied script reproduces X’s own peak, 494114680693632162318569565806744468898092, in 1,027 shortcut steps to 1. It does not re-enumerate the smaller starts. For n≤X every odd-run start plus one is <2^139, so d≤139s.

We record the simple arithmetic that excludes that last possibility. If p/q<log₂3 and e=q ln3−p ln2, then qΛ+de=(qk−pd)ln2≥ln2. Taking (p,q)=(9881527843552324,6234549927241963), n>B and s≤93 yields d>1.27·10^17 (the script verifies this with rational enclosures). Thus n>X. We also use Rhin’s logarithm bound in the form stated by Rozier–Terracol, Prop. 6.3: Λ≥k^−13.3.

## 2. Run bounds and a weighted refinement

Set A=317/200>log₂3 and G_t=1+A+⋯+A^(t−1), with G_0=0. If a segment starts at height L=log₂(a+1)<H, it has at most HG_t odd steps in t runs: each odd step increases the height by log₂(3/2), each even step decreases it, and an odd run length is at most the height of its start. Given r+1 height-<H starts including the initial one, cut before each. The sum of their bounds is ≤H(G_{s−r}+r); the largest sum is attained by putting all excess segment length into one segment.

For a completed odd run of length l followed by b≥1 even steps and a next odd-run start a'≥n>X, write L'=log₂(a'+1). The exact formula gives
    L' ≤ L+.585 l−b+.001,
because the discrepancy after the even block is at most log₂(1+1/a')<.001. Since l≤L and b≥1, it follows that L'−1.7≤A(L−1.7). A segment from height <H therefore contributes at most (H−1.7)G_t+1.7t odd steps.

From Rhin and Λ<s/n we have n<93(2d)^13.3. For 2^j≤d<2^(j+1), j≥73, the original run bound would give d<G_93[7+13.3(j+2)]<2^j. The base j=73 is verified by the script; the right-hand bound grows by a factor less than 2 each time j increments. Hence d<2^73. If d≥2^72, the same bound at j=72 gives d<7·10^21; smaller d satisfy that inequality directly. We use this sharper cap in the first rational bracket.

## 3. The finite local certificate at height 76

Let the first three odd runs from a start x have lengths a,c,e, with intervening even lengths b,f. Put x+1=2^a u with u odd, J=2^b, D=2^(b+c), F=2^f. If x+1<2^76 then 1≤u≤M=2^(76−a)−1; the second run starts at y with y+1=(3^a u+J−1)/J. For a+c≥85, this numerator would be divisible by J·2^(85−a). Taking the least residue of u modulo that power of two is enough to reject all possibilities: the checked residues all exceed M. This uses 3,827 comparisons.

Now c≤84−a. Call a triple exceptional if .585(a+c+e)−b−f≥46. For each a,b,c,f the least allowable e is
    R=max(1,ceil((46000+1000(b+f))/585)−a−c).
For E=2^R the necessary divisibility is
    DFE divides 3^(a+c)u + 3^c(J−1) + D(F−1).
Its modulus exceeds M. The verifier checks the forced residue, then checks the exact run lengths by valuations. The loop cutoffs are just the upper bounds with u=M or v=floor((3^a M+J−1)/D), where v=(y+1)/2^c; they are monotone in b,f for fixed earlier parameters. It finds 13 genuine local tuples in 1,728,052 comparisons, all with a+c+e≤85 and the fourth odd run of length ≤2. These tuples are not claimed to be first-crossing counterexamples.

## 4. Arithmetic closure

For a strict bracket p/q<log₂3<P/Q with Pq−pQ=1, put E=P ln2−Q ln3. If d<Q+q, then Λ≥E. Indeed, write (k,d)=u(P,Q)−v(p,q) with u=qk−pd≥1 and v=Qk−Pd. If v<0 then d≥Q+q, a contradiction; otherwise the two log errors add. All four brackets below are exactly checked by the verifier. From d<7·10^21 the first gives XΛ>.209.

* If the initial height is ≥76, there must be ≥4 starts with height <84: otherwise XΛ<3X/(2^76−1)+93X/(2^84−1)<.106. Use 3 restarts, yielding d≤84(G_90+3).
* If the initial height is <76 and the first triple is not exceptional, the pair bound gives its total ≤209. The fourth height is <76+46−1+.003=121.003. The weighted bound for the remaining ≤90 runs gives d<210+119.303G_90+153. If fewer than four runs exist, the same numerical upper bound holds without a fourth height.
* If the first triple is exceptional, its first four runs total at most 87 odd steps, so the fifth height, if present, is <76+.585·87<127. Hence d≤87+127G_89.

All cases give d<2.052·10^20. The next bracket now gives XΛ>8.02. At most five starts of height <76 would give XΛ<5+93X/(2^76−1)<7.91, so use r=5 and obtain d<5.21·10^19. The third bracket gives XΛ>23.8. At most twenty such starts would give XΛ<20+2.91, so use r=14 and obtain d<8.25·10^17. The fourth bracket forces XΛ>357, contradicting XΛ<93.

## Reproduction and references

Run the accompanying file with Node.js: node verify-terras-93.js. It uses BigInt only for the certificates, with fixed-point rational enclosures of logs. The short two-run and weighted three-run routines cover *local* trajectories, not all starts up to X.

- Elias De Jesús, [Realizer Bounds and Repetition Constraints at the First Coefficient Crossing in the 3x+1 Problem, v4](https://hexagonmath.org/2611.00459v4), especially Theorem 8 (81 runs). The run-height and restart approach is adapted from this work.
- Olivier Rozier and Claude Terracol, [Paradoxical behavior in Collatz sequences](https://arxiv.org/html/2502.00948v5), Corollary 5.4 and Proposition 6.3 (Rhin).
- David Bařina, [Improved verification limit for the convergence of the Collatz conjecture](https://doi.org/10.1007/s11227-025-07337-0), §6 (path record).
