# Two models that satisfy the abstract inputs

A conditional result can be vacuous if its premises are incompatible. The following explicit examples check compatibility on paper. They use the actual grid weights, an iid binary reference, and records with different tail behavior. These are separate mathematical controls, outside the Lean certificate. Neither is the random lacunary experiment.

## A common grid

Take $a=16$, unit epochs starting at $u_i=16+i$, and $m_i=\lceil\log u_i\rceil$ equal cells per epoch. Sample at the left endpoint $y_{ij}$ of each cell. Take $w(v)=\alpha\log(\max(2,v))$ with $\alpha=1$ or $2$. Its average $B$ over the preceding interval of length $\log2$ obeys

$$
\alpha\log(L-\log 2)\le B(L)\le \alpha\log L,\qquad L\ge16.
$$

Within an epoch, $1/2\le (\log L)/m_i\le2$, and the oscillation of $B$ is at most $2\log((u_i+1)/(u_i-\log 2))<1$. These bounds give a precision grid. Comparison with $L^{-\alpha}\log L$ gives convergence for $\alpha=2$ and divergence for $\alpha=1$.

## Convergence with a nonstationary first letter

Take $\alpha=2$, a single parameter and a single environment, empty missed-excursion events and $Q_{ij}=B(y_{ij})$. The single-window bounds hold with $K=0$. Let $P$ be the iid fair binary law. Set $M=P$, draw a record $Y'$ with law $P$ and obtain $Y$ by forcing the first bit to zero. The coupling agrees from index 1. The conditional kernel concentrated on the unique environment satisfies the mixture and domination conditions.

Take a one-point sampled space, $\chi=1$, $S_t=H_t=t$, $r_t=F_t=0$ and slack $t/2$. Every cap inequality holds. The failure event is empty. Each suffix of $M$ has law $P$. For every horizon use the reference product with a point mass at zero for the auxiliary real coordinate. The joint density, full density and kept density are all one. Discards are empty and defects vanish. This supplies every finite-prefix bound, including the prescribed inverse-linear budget.

As a direct check, the true record density with respect to $P$ is twice the indicator of first bit zero. Its later suffix laws equal $P$. This example tests why the true record need not itself have law $P$.

## Divergence with a nonconstant recoverable point

Take $\alpha=1$. Let the base space carry independent uniform variables $X_i$ on $[0,1]$ and an independent fair bit $Z$. In epoch $i$, lay out disjoint half-open subintervals of lengths $p_{ij}=\exp(-B(y_{ij}))$ inside $[0,1]$. They fit since

$$
\sum_{j<m_i}p_{ij}\le\frac{\log u_i+1}{u_i-\log 2}<1 .
$$

Let $E_{ij}=S_{ij}$ be membership of $X_i$ in the corresponding interval, and $U_{ijk}=E_{ij}\cap E_{ik}$. Take $Q_{ij}=B(y_{ij})$, $K=0$, $c=\kappa=1$ and $R_{ijk}=B(y_{ij})+(k-j)$ for $k\ge j$. Each normalized single probability is one. The normalized joint probability is one on the diagonal and zero off it. The blocks $\{i\}$ are disjoint even before passing to a residue class. All array values outside the required index ranges can be filled arbitrarily.

Use a single parameter, a fair-bit kernel and the map projecting onto that parameter and $Z$. Domination holds with equality. Take $D_i$ to be the entire parameter–bit space. Let $Y$ repeat $Z$ forever. Use the same fair iid reference as before. In epoch $i$ the only good horizon is $N=2i+1$. The candidate domain is $\{0,1\}$. Set $\chi=1$, the early mean to the indicator of $z=y_i$, and the late total to the indicator that all bits from $i$ through $2i+1$ equal $z$. The threshold and cap are both $1/2$. Both scores are Borel and use only the permitted block.

The true scores are always one. Declare every candidate resonant. The nonresonant bound is then vacuous, while each separated candidate has early mean zero, giving a gap of one. A reference cover is the event that the block is constant. Its probability is $2^{-(i+1)}$, which is summable. Use one-point noise at every coordinate and let the code repeat the indicator of the real input being one. The joint domination is equality and the coding hypotheses hold identically.

As a direct check, the record is supported on two constant sequences of reference probability zero. The tail event “eventually all ones” has probability $1/2$ and identifies the bit.

## Interpretation

These examples show why the input verification is essential. The abstract grid and record estimates can coexist even when the record ignores the excursion process. To settle the paper's theorem in Lean, the witnesses must be constructed for its specified random experiment, with the correct conditional laws and actual likelihoods.
