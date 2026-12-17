# Deep audit of A Tail Dichotomy for Random Lacunary Codings

Revision 5 · 16 December 2026 · Internal review of the manuscript by Robin Gounder and Samuel Schmidt

This historical audit describes the first verification package. See [Theorem 16](theorem16/FORMALIZATION.md) and [Lemma 18](lemma18/SCOPE.md) for subsequent work.

## Finding

I found no counterexample to the principal conclusions under the hypotheses in revision 4. Two passages needed tighter wording, and two estimates now have explicit bounds that are also checked in Lean. No numbered conclusion was withdrawn.

**Assessment for submission.** The current evidence supports circulating this manuscript for expert review. All 26 numbered results have arguments on paper. None has an end-to-end formal proof under the exact hypotheses of the manuscript. A reader should treat the proof of the critical precision transition and the dimension classification as research claims awaiting independent mathematical review.

## Why the earlier Lean checks missed two errors

Revision 3 incorrectly identified a closed neighborhood of radius zero with the assigned half-open label at a cut. It also used an ambient ball where the cell was restricted to the support. Revision 4 repaired those statements in prose. Its 11 Lean declarations dealt with overlapping windows, integrability, harmonic averages and centered grids. Neither faulty inference appeared in those declarations. Replaying all of them could never have caught either error.

Revision 5 checks the posterior mass inclusion and the assigned-label identity, including zero channel entries. It also checks the contraction after enlargement given the mismatch probability, a bound on the conditional integrand and a sufficiently small cut cost. The hypotheses on the support, the phase density and the probability of distinct rows still require the written arguments. A kernel check will accept a correct implication even when its application elsewhere is mistaken.

## Review process

Six separate AI reviews examined the dilation and competitor estimates, likelihoods and dimensions, transition profiles, rounding and coupling, moving boundaries, and rotations and Hausdorff measure. Two further reviewers were given statements alone to reconstruct the moving-boundary probability with an unspecified constant and the weighted rotation criterion. Their derivations are included in the archive. They are additional mathematical arguments, with shared dependencies on diffusion theory or continued fractions. This is internal review, with no external referee or priority certification.

The [coverage map](COVERAGE.md) lists all 26 results. [REPROOF.md](REPROOF.md) checks Lemma 18 by an alternative strong approximation and cycles through the negative level. [ROTATION.md](ROTATION.md) checks the series equivalence using dyadic intervals starting from each denominator.

## Corrections and changes

| Location in revision 5 | Finding and remedy |
| --- | --- |
| Abstract and §6 | The critical Brownian profile is a limit in distribution over environments. At fixed typical scales there are subsequences approaching each extreme. The abstract now distinguishes the two. |
| §§5.1 and 7.4 | Made the support restriction and the cut-event cost explicit. The new contraction inequality remains valid when row mismatch and boundary proximity occur together. |
| §8 | Specified representatives inside their cells and measurability of general partitions. For disjoint blocks the proof now accounts for the time lost at the start before applying the functional limit theorem. |
| Theorem 16, p. 23 | The sentence about the existence of the corrected point on the convergence side refers to equal bins. A count bound alone allows one bin with representative $a$. Then $j^{-1}\log\prod_{i\le j}(A_i/a)\to\chi-\log a>0$. This disproves the broader reading. The absolute continuity conclusion in part 1 does not require the correction product. |
| Lemma 18, p. 26 | The normalized error from discarded events is $\epsilon e^Q$. The revision bounds this quantity explicitly. An additive estimate tending to zero by itself would be insufficient. |
| Theorem 22, p. 33 | The final strip discards **at most** $2\log U+O(1)$ indices. There may be none. For the golden-ratio conjugate at most one integer lies in each eligible log interval. Of 80 consecutive intervals tested, 42 were empty. The proof already used the correct inequality on $k$. |
| Theorem 22, p. 33 | Replaced the dyadic tail estimate in the manuscript by a shift of the decreasing weights. This handles the no-cutoff case and $\delta=0$ without a division by $\delta$. The extended finite sum is bounded on both sides by constant multiples of its initial weight sum. |

## Principal checks outside Lean

**Conditional probability.** The fixed-input coupling averages over the preceding multiplier. A uniform conditional Fourier decay rate for an arbitrary bounded density would be unjustified. The product recurrence retains the preceding growth indicator and pays at most a polynomial times $\exp(-\chi(j-1)/4+\chi J/8)$ at $j>J$. In the noisy discard proof, restoring mass requires the forward likelihood. In the rounded experiment, integrating over the hidden splits within pairs precedes the coupling of letters. The predictable thinning calculation concerns the separate modified marginal with iid multipliers. Transferring a conditional independence assertion across these two constructions would be unsafe.

**Moving boundary.** The two derivations give the same coefficient $e^{-D/2}/(2\sqrt\pi)$ for the integrated hazard. The choice $D=C_*$ therefore gives $1/\log 2$. Deterministic cycle cutoffs avoid conditioning on durations that are dependent on maxima. The cumulative intensity error is $O(\log L/\sqrt L+L^2/T+T^{-1/4}\log L)$ and the sum of squares is $O((\log L)^2/T)$. The timing errors are polynomially small in $T$, sufficient since $Q=O(\log L)$ and $T=e^L$. The independent derivation uses the [KMT bound stated by Ye and Austern](https://arxiv.org/pdf/2508.03833#page=1). The coefficient 2 for a related running maximum already occurs in [Khoshnevisan and Levin, equation (3.6)](https://arxiv.org/pdf/math/0511429#page=7).

**Two sides of Theorem 16.** On the convergence grid the variation of the moving mean over a cell is bounded, and the long runs supply more marks than the likelihood fluctuation cost. On the divergence grid the pairwise comparison is taken on the union of the overlapping windows. A single divergent residue class of epochs gives disjoint copied increments because $e^{-3}<1/16$. The comparison error before a window is $O(k)=o(\sqrt D/L)$ in the notation of §9.3. Success and uniqueness estimates are proved before selecting good horizons. At fixed bins the corrected point has a density, and the probability of any late comparison cut is summable. The posterior for the original point can still have full source dimension.

**Rotation and dimension.** On a retained block the perturbation penalty has $kH^2\le e^2/(q^2U^3)$. Errors from the omitted lower ranges sum even at the logarithmic endpoint because $(1+\log q_i)/q_i$ is summable. At $\delta=0$ the main weight sum grows as $\log M=2\log D_i$. For the lower dimension estimate it is necessary to allow infinitely many terms tending to zero. The retained indices with $U_i^{s/2}/q_i\ge i^{-2}$ suffice. For Theorem 25 the enlarged balls cover every real point eventually after truncating grid centers to $[-j,j]$ on level $j$. Their original radii tend to zero and the gauge ratio is monotone, as required by [Beresnevich and Velani, Theorem 2](https://arxiv.org/pdf/math/0412141#page=7).

## Negative controls

Three unchanged proof modules were accepted. In five separate temporary copies only the theorem statement was altered. Each existing proof failed within its body. A failed proof by itself says little about truth. The following explicit counterexamples show why each alteration is false.

| Alteration | Counterexample |
| --- | --- |
| Omit posterior support | Put mass one at zero, take $K=\{1\}$ and the ball of radius $1/2$ at zero inside the grid interval $[-1/2,1/2)$. The restricted cell has mass zero. |
| Maximize over two rows before computing the assigned affinity | True and assigned rows $(1,0)$ and $(0,1)$ at a cut give affinity zero. Allowing the true row in the maximum gives one. |
| Allow twice the cut budget | Take both events to be the whole probability space, $\eta=M=1$, $\lambda=0$ and conditional integrand one. The weakened hypotheses hold but the proposed upper bound is $1/2$. |
| Remove $e^Q$ from the lower additive error | Use one cycle, $p=Q=0.1$, $E=0$, $\epsilon=0.2$ and $P=0.7$. Then $e^{-0.02}-0.2>0.7e^{0.1}$. |
| Reverse the monotonicity of the weights | With weights $(0,1)$, $m=1$, $N=2$ and $t=a=1$, the initial sum is zero but the weighted sum is $e^{-2}$. |

Independence between epochs is also essential in the form used here. Take one window per epoch and a common uniform variable $U$ on $(0,1)$. The events $U\le 1/i$ have divergent total probability and satisfy the within-epoch estimates. Their tail unions shrink to the empty set.

## Verification record and limits

The archive includes Lean 4.34.1 configuration, pinned Mathlib, a clean compilation log, 17 public axiom reports and a fresh kernel replay including imported declarations. The only reported axioms are propext, Classical.choice and Quot.sound. The [Lean checker implementation](https://github.com/leanprover/lean4/blob/v4.34.1/src/LeanChecker.lean#L51-L62) uses Lean's own kernel. This is not a second proof assistant or a source rebuild of the entire dependency tree.

The finite checks cover 4,368 word, channel and cap combinations, 8,000 perturbed Gaussian comparisons, 27 harmonic quadratures, 320 cutoff cases, 27 direct rotation sums and 48 deterministic cycle-intensity quadratures. Only the finite likelihood, support examples and rational grid calculations use exact arithmetic where specified. Floating-point checks use sample parameters. They do not prove asymptotics, path survival probabilities or convergence of infinite series.

For a human referee the highest-value remaining work is to check the application of the uniform estimate in Lemma 18 to both grids in §9, the passage from pair data back to the original fixed-bin law, and the continued-fraction and Hausdorff measure arguments in §10. The formalized components cannot decide these questions.
