# Independent derivation of the rotation series criterion

A reviewer received the weighted series and the proposed continued-fraction criterion only. This version expands the dyadic argument. It checks the arithmetic step in Theorem 22 after the reduction to a rotation sum. It does not derive that reduction or the Hausdorff dimension conclusion.

Write $\|x\|$ for distance to the nearest integer. Let $0<\alpha<1$ be irrational, $a>0$, $0\le\delta<1/2$ and $\theta\in\mathbb R/\mathbb Z$. Consider
$$
\sum_{n\ge3}\frac{(\log n)^{\delta-1}}n
 \exp(-a\log n\,\|n\alpha+\theta\|^2).
$$
This has the same convergence behavior as the grouped sum in equation (33). On $e^k\le n<e^{k+1}$ the weights are comparable and changing $\log n$ to $k$ inside the exponential costs a factor at most $e^{a/4}$.

For consecutive denominators $q=q_i$, $Q=q_{i+1}$ let $U=\log Q$, $\rho=\|q\theta\|$, $B=(q/\rho)^2$ and $T=\min(U,B)$, taking $B=\infty$ when $\rho=0$. Thus $T=D_i^2$. Omit finitely many starting indices. Partition $[q,Q)$ into $[N,2N)$ with $N=2^j q$ for $j\ge0$, stopping at $Q$ and clipping the last interval. Write $x=\log N$ and $h=\log 2$. All constants below may depend on $a,\delta$.

## Upper estimate

Replace $\alpha$ by $p_i/q$. The displacement for every retained $n<Q$ is at most $1/q$. Each string of $q$ successive integers before displacement gives a translated grid. The number of displaced points in any distance interval of length $x^{-1/2}$ is $O(1+q/\sqrt x)$, by thickening that interval by $1/q$ on each side before counting. Sum over the distance shells $[j/\sqrt x,(j+1)/\sqrt x)$ with factors $e^{-aj^2}$. Clipping the last block can only reduce the bound. The contribution for this $N$ is therefore
$$
O\left(x^{\delta-1}(x^{-1/2}+q^{-1})\right).
$$
The $x^{\delta-3/2}$ terms sum globally. Indeed $q_{i+2}\ge2q_i$ bounds the number of denominator intervals starting in any unit log interval, at most one starts before it and overlaps its interior, and the step within one interval is $h$.

If $T=U$, the remaining sum at this denominator is at most $Cq^{-1}U^\delta$ for $\delta>0$ or $Cq^{-1}(1+\log U)$ for $\delta=0$. If $B<U$ and $2N\le Q/\sqrt U$, the displacement is at most
$$
\frac1{q\sqrt U}\le\frac{\rho}{2q}
$$
for $q\ge2$ by $B<U$. Every distance is therefore at least $\rho/(2q)$. Use half the exponent to get $e^{-ax/(8B)}$ and the other half for the shell estimate. Summing the $q^{-1}$ terms up to $x=B$ and then over dyadic ranges of $x/B$ yields respectively $O(q^{-1}B^\delta)$ or $O(q^{-1}(1+\log B))$. There are at most $O(1+\log U)$ remaining intervals, all at $x\asymp U$. Their $q^{-1}$ terms total $O(q^{-1}(1+\log U)U^{\delta-1})=O(q^{-1})$, even for arbitrarily large jumps.

## Lower estimate

For $x+h\le T/2$ the interval is complete. There are exactly $N/q$ full strings and each has a point within $\rho/q+e^{-U/2}/q$ of zero. Indeed $2N\le e^{U/2}$ controls drift from the initial phase and the rational grid contains a point at distance $\rho/q$. Since $\log n\le T/2$ and $T\le B,U$, the Gaussian there is bounded below by a positive constant. The interval contributes at least $c x^{\delta-1}/q$.

Integral comparison from $\log q$ up to $T/2-h$ now gives the lower bound
$$
\frac{c F(\sqrt T)-C(1+\log q)}{q},
\qquad
F(y)=\begin{cases} y^{2\delta}&\delta>0,\\ \log y&\delta=0.\end{cases}
$$
For $\delta=0$ the comparison uses $\log T=2\log \sqrt T$. The error term covers the omitted initial segment and remains adequate if no complete interval qualifies. Indeed then $T\le 2(\log q+h)$.

The errors sum absolutely since every second denominator at least doubles. Combining the upper and lower bounds proves the equivalence with divergence of $\sum_i F(D_i)/q_i$. The proof uses the same elementary continued-fraction inequality as the paper but a different partition and a different treatment of the cutoff.
