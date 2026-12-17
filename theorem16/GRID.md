# Matching the two manuscript grids

This is a hand proof for the rounded sample locations in §9. It narrows the deterministic work remaining between the paper and [PrecisionGrid](lean/PrecisionWindows.lean). It is outside the kernel replay. The useful choice on the divergent side is to give the samples equal integration cells while leaving the test horizons exactly as printed. This absorbs the remainder after taking a floor.

Write $B=\bar w$ and $H(s,t)=(\log 2)^{-1}\int_s^t w(v)\,dv$. Let $x$ be an epoch's left endpoint, $u=\log x$. For all sufficiently large $x$, the growth condition gives constants $0<c_*\le C^*$ independent of the epoch such that

$$
c_*u\le w(v)\le C^*u\qquad(x-2\le v\le x+1).
$$

On $[x-1,x+1]$ the moving mean therefore has derivative of absolute value at most $2C^*u/\log 2$. The [endpoint derivative](lean/GridOscillation.lean) only uses continuity. Throughout either epoch $u\le\log v\le2u$.

## Finite integral

Use $x=i$ and $m=\lceil u\rceil$. With $t_j=x+j/m$ and $y_j=t_j$, the scaled widths lie in $[1/2,2]$, and $|B(v)-B(y_j)|\le2C^*/\log 2$ on the cell. The paper takes $N=\exp(\exp y_j)$ here, with no floor on $N$.

The lower integration endpoint is $y_j-\log 2+\log(1+6/u)$ and the upper is $y_j+\log(1-1/u)$. The total length removed is at most $8/u$ by [hazard_shift_bounds](lean/HazardIntervals.lean). Hence

$$
Q_j\ge B(y_j)-8C^*/\log 2.
$$

This is the numerical bound `hQ`. The probabilistic bound `hF` still requires uniform relative accuracy in Lemma 18.

## Infinite integral

Set $x=i/5$, $m=\lfloor u/5\rfloor$, $t_j=x+j/(5m)$ for $0\le j\le m$, and $s_j=x+j/u$ for $0\le j<m$. Use the actual samples

$$
N_j=\lfloor\exp(\exp s_j)\rfloor,\qquad y_j=\log\log N_j.
$$

For $u\ge10$ the cell width lies in $[1/u,2/u]$, so the scaled widths lie in $[1,4]$. The deterministic offset satisfies

$$
0\le t_j-s_j=\frac jm\frac{u-5m}{5u}<\frac1u.
$$

For $T=\exp(\exp s_j)$ large, $\lfloor T\rfloor\ge T/2$ and $\log\lfloor T\rfloor\ge(\log T)/2$. The derivative of $\log\log T$ and the mean value theorem give

$$
0\le s_j-y_j\le\frac4{T\log T}\le\frac1{2u}
$$

uniformly for sufficiently late epochs, since $T\ge\exp(\exp x)$. Thus $y_j\le t_j$, $y_j\ge x-1$, and $0\le v-y_j\le 7/(2u)$ for every $v$ in cell $j$. The oscillation constant $7C^*/\log 2$ suffices for all cells, including the last one. This also supplies a displacement bound of 7 for [logWindow_grid_iff](lean/GridOscillation.lean).

For $j<k$, the one-sided rounding estimate gives $y_k-y_j\ge(k-j-1/2)/u\ge(k-j)/(2u)$. The latter inequality also holds for $j=k$. Put $s=-\log(1-2/u)\in[0,4/u]$. Then the single hazard and the union hazard satisfy

$$
\begin{aligned}
Q_j &=H(y_j-\log2-s,y_j)\le B(y_j)+4C^*/\log 2,\\
R_{jk}&=H(y_j-\log2-s,y_k)\ge B(y_j)+\frac{c_*}{2\log 2}(k-j).
\end{aligned}
$$

Indeed the two integer windows overlap for all sufficiently late epochs. The log ratio $\log N_k/\log N_j$ is at most $\exp(1/5+1/(2u))$ and multiplying by $1/2-1/u$ gives a number strictly below one, uniformly away from one. The second lower endpoint therefore precedes the first upper endpoint, also after taking the ceiling. These bounds give the `shift` and `gap` fields of [RecoveryWindows](lean/PrecisionWindows.lean).

Finally, the last horizon in epoch $i-16$ is at most $\lfloor\exp(\exp(x-3))\rfloor$. This is bounded by the current cutoff $\lfloor\exp(\exp(x)/16)\rfloor$ because $e^3>16$ (already the Taylor sum through degree four exceeds 16). Thus index blocks open at the cutoff and closed at the last horizon are disjoint within each residue class. Starting the grid later by an integer number of epochs simply permutes the residue classes.

The arguments give deterministic inequalities. They leave the event constructions, their measurability in the copied increments, and the survival and endpoint probability estimates as distinct obligations.
