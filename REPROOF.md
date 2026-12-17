# Independent derivation of the moving-boundary probability

This note checks the constant and uniformity in Lemma 18 of revision 5. The initial reviewer was given only the mathematical statement with an unspecified real constant $D$, without the manuscript's proof or its choice of $C_*$. This write-up expands that derivation. It relies on a strong approximation theorem and, like the paper, uses regeneration of an Ornstein–Uhlenbeck process. The two derivations therefore share some mathematical inputs.

## Statement under test

Let $V_j$ be the sum of $j$ bounded iid centered real increments of variance $\tau^2>0$. Write $T=\log N$, $L=\log T$ and $\ell_j=\log\log j$. Fix $D\in\mathbb R$. Assume $c\log v\le w(v)\le C\log v$ and $|w'(v)|\le C v^2$ for a fixed eventually positive $C^1$ function and fixed $c,C>0$. Fix $\alpha>0$ and consider $\alpha\le a<b\le1$ with $b-a\ge\alpha$.

Let $P_N$ be the probability that at all integral $j\in[N^a,N^b]$,
$$
\frac{V_j}{\tau\sqrt j}\le
(2\ell_j+\log\ell_j-2\log w(\ell_j)+D)^{1/2}+\epsilon_j,
\qquad |\epsilon_j|\le K/L.
$$

The result, uniformly over endpoints and these deterministic errors for fixed $K$, is
$$
P_N=(1+o(1))e^{-Q_D},\qquad
Q_D=\frac{e^{-D/2}}{2\sqrt\pi}
\int_{L+\log a}^{L+\log b} w(v)\,dv .
$$

## 1. Couple directly to a Brownian path

Normalize the increments by $\tau$. The [Komlós–Major–Tusnády inequality as stated by Ye and Austern, p. 1](https://arxiv.org/pdf/2508.03833#page=1) applies since the increments have a finite exponential moment. With failure probability at most $N^{-2}$ it gives maximum discrepancy $O(\log N)$ up to $\lceil N\rceil$ from Gaussian partial sums. Fill the Gaussian path with independent Brownian bridges. Reflection and a union bound give oscillation $O(\sqrt{\log N})$ on all unit intervals except with probability $O(N^{-2})$, choosing a large constant. At integer times $|B_j|/\sqrt j=O(\sqrt{\log N})$ simultaneously at the same cost by the Gaussian tail. These estimates also handle changing the normalizing square root by one time step.

On $s\in[aT,bT]$ put $X_s=e^{-s/2}B_{e^s}$ and
$$
f(s)=(2\log s+\log\log s-2\log w(\log s)+D)^{1/2}.
$$
The normalized discrepancy is $O(\log N/N^{\alpha/2})=o(1/L)$. Every time in the interval before the logarithmic change is within one of a retained integer. Since $|f'|=O(L^{3/2}/T)$ even on a slightly extended interval, continuous survival at levels $f\pm(K+1)/L$ bounds the desired probability from the two sides up to the coupling failures.

## 2. Use cycles through the negative level

The stationary process $X$ has generator $(\partial_{xx}-x\partial_x)/2$. Wait for its first zero after $aT$, then use cycles from zero to $-1$ and back to zero. Write $H(u)=\int_0^u e^{y^2/2}\,dy$ and $A=H(1)$. For $v>0$ the maximum can reach $v$ only on the outward leg. The hitting probability on $(-1,v)$ follows by optional stopping of the scale function $H$,
$$
p(v)=\frac{A}{A+H(v)}.
$$
This differs from the paper's exact positive-cycle probability $A/H(v)$, a useful independent check on the leading constant.

For the upward passage from $x$ to $y$ the expected duration is
$$
2\int_x^y e^{z^2/2}\int_{-\infty}^z e^{-u^2/2}\,du\,dz .
$$
Differentiation gives generator $-1$. Localization at $-R$ then passage to the limit is valid since the expected-time candidate grows logarithmically there and the exit probability to $-R$ is $O(1/H(R))$. Reflecting the downward leg and adding the two integrals gives $\mu=2\sqrt{2\pi}A$ for the mean cycle duration. For the second moment use twice the expected integral up to the hit of the remaining mean hitting time. The same potential formula with the inner integrand multiplied by that mean gives a finite upper bound by logarithmic growth and the Gaussian factor. The initial delay has finite expectation by stationarity.

## 3. Use deterministic cutoffs

Put $u=\min_{[aT,bT]} f-(K+2)/L$. Starting above $u/2$ costs $O(T^{-1/5})$. Starting below it costs at most $H(u/2)/H(u)$ for an exceedance before zero, which is also $O(T^{-1/5})$. Markov's inequality controls an initial delay larger than $T^{3/4}$. Kolmogorov's maximal inequality for centered cycle durations through $\lceil 2T/\mu\rceil+2$ cycles puts all starting times within $2T^{3/4}$ of $s_i=aT+i\mu$ except with probability $O(T^{-1/2})$ plus the delay error.

Each relevant cycle then stays within $3T^{3/4}$ of its scheduled start. The barrier changes by $O(T^{-1/4} L^{3/2})=o(1/L)$. For an upper survival bound include cycles scheduled through $bT-4T^{3/4}$ at levels $f(s_i)+(K+2)/L$. For a lower bound include those through $bT+4T^{3/4}$ at levels $f(s_i)-(K+2)/L$ and subtract the exceptional probabilities. Both products concern unconditional iid cycle maxima at deterministic indices. Conditioning on the duration bounds before multiplying would require a further argument.

## 4. Recover the constant

Using $H(v)=e^{v^2/2}v^{-1}(1+O(v^{-2}))$ gives, for either set of levels,
$$
\frac{p(f(s_i)\pm(K+2)/L)}{\mu}
=\frac{e^{-D/2}}{2\sqrt{\pi}}\,
\frac{w(\log s_i)}{s_i}\big(1+O(L^{-1/2})\big).
$$
Indeed $f(s_i)/\sqrt{\log s_i}=\sqrt2+O(\log L/L)$ and $A/H(f(s_i))=O((\log L)/T)$. The extra denominator term in the negative-cycle calculation is negligible. The derivative of $w(\log s)/s$ is $O(L^2/T^2)$, so the grid quadrature costs $O(L^2/T)$ and the two cutoff shifts cost $O(T^{-1/4}\log L)$. Total exceedance probability summed over cycles is $Q_D+o(1)$ and the sum of squares is $O((\log L)^2/T)$. The logarithm of each product is $-Q_D+o(1)$. Since $Q_D=O(\log L)$, all additive exceptional probabilities above are $o(e^{-Q_D})$.

The coefficient equals $1/\log 2$ precisely at $D=2\log((\log 2)/(2\sqrt\pi))$, the constant in the paper. The coupling here is an alternative check. The manuscript's proof uses its own Brownian embedding. Neither stochastic derivation has been formalized in Lean.
