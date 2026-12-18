# Which claims does the formalization cover?

This table includes the initial 17 checks and the [direct proof of Lemma 18](lemma18-discrete/README.md) added in v1.1.0. Later conditional results are documented in the [Theorem 16 supplement](theorem16/FORMALIZATION.md) and [Lemma 18 supplement](lemma18/SCOPE.md).

Revision 5 · Page numbers refer to the first page of each statement. All entries use the manuscript's numbering. An em dash means there is no dedicated Lean declaration for that step. **Lemma 18 is verified end to end by a discrete proof.** For the remaining entries the third column identifies supporting results only. The 17 public declarations, including auxiliary results, are listed by name in [Audit.lean](lean/Audit.lean). See [the file guide](README.md) for precise input conventions.

| No. and result | Page | Lean component | Principal argument still on paper |
| --- | ---: | --- | --- |
| 1. Tail dichotomy | 2 | posterior_ball_bound | Combine separation, singularity, the active-parent estimate and fiber dimension. Obtain almost sure posterior support before using the ball estimate. |
| 2. Separation | 2 | — | Two classes of competitors, growth-event restriction and the iterated-logarithm gain, including the factor two from the binomial cost. |
| 3. Averaging a restriction | 3 | — | Gaussian majorization, the regularity estimate for annuli, and the Fourier approximation of step functions. |
| 4. One fixed input | 3 | — | Average over the preceding scale, couple the finite pair of bin and label, then sample the multipliers within the chosen pairs. |
| 5. Product estimate | 5 | — | Preserve the previous growth indicator, bound the two-step remainder uniformly in the initial index, and iterate the recurrence. |
| 6. First-passage estimates | 7 | — | Counts, the telescoping comparison, almost sure uniformity in the horizon and approximation of the infinite record. |
| 7. Off-transition rates | 8 | — | Exponential slack and strong-law uniformity for the scale sums. |
| 8. Prefix information | 9 | — | Weighted second moment under the product law, change of measure and the reverse likelihood ratio bound. |
| 9. Transition profiles | 10 | — | Joint functional limits with common scales, convergence of moments and almost sure subsequences. |
| 10. Mutual information threshold | 12 | posterior_ball_bound, assigned_affinity, enlarged_contraction | Likelihood truncation, density comparisons, mismatch probability and cut-neighborhood estimate, competitors and tail identification. |
| 11. Finite noisy records | 16 | — | Conditional crossing inequalities, vector coupling, mixed second moment and disjoint subsequences. |
| 12. Coarse bins | 17 | — | Independence of the full reference sequence from the full bin sequence and exponential discrepancy after averaging. |
| 13. Fine rounding | 17 | — | First-scale smoothing, posterior disintegration, compatible comparison scales and saturation under finite changes. |
| 14. Growth-rate rounding | 19 | — | Negative excursions, simultaneous candidate exclusion, posterior concentration and conditional zero-one. |
| 15. Simultaneous equality | 20 | — | Product slices, averaged split kernels, number of marks and the separate predictable-mask likelihood argument. |
| 16. Precision integral test | 23 | Components of 18 and 19 below | From the window lemma to the mark count or favorable epochs, then transfer to the true record at fixed bins. |
| 17. Boundary cases | 23 | critical_integrability, windowMean_continuous, windowMean_error, oscillatory_test | The oscillatory integral criterion is formal. Applying it to actual bins needs 16. The constant-coefficient case also uses elementary integral comparison. |
| 18. Moving boundary | 24 | [lemma18_scales](lemma18-discrete/lean/LogProducts.lean) | The conclusion is proved in Lean. The original Brownian route remains conditional. See the [discrete proof](lemma18-discrete/note/Lemma-18-Discrete-Proof.pdf). |
| 19. Unique passing candidate | 28 | overlapping_windows, infinitely_many_epochs | Verify single-window and overlap estimates for the actual copied events, select independent epochs, transfer successes and eliminate competitors. |
| 20. First logarithmic correction | 30 | — | Compare counts and mesh with the two sides of 17. |
| 21. Bounded variation schedules | 30 | — | Construct pointwise envelopes, control their integrated difference and transfer count and mesh inequalities. |
| 22. Phase classification | 31 | harmonic_mean, modulation_mean, freeze_amplitudes, rotation_cutoff and the two grid declarations in 23 | Integral to rotation sum, arithmetic assignment of blocks, perturbation and cutoff hypotheses, summable losses, comparison with power or logarithmic sums, density and dimension. |
| 23. Gaussian grid | 32 | grid_gaussian_bounds, perturbed_grid_gaussian_bounds | Permute and center the circle grid, rescale to mesh units and translate constants. Both centered inequalities are formal. |
| 24. Rapidly growing grids | 34 | — | Construct a nested measure with ball estimates at every intermediate scale. |
| 25. Exact levels | 34 | — | Limsup covers, application of the mass transference principle on the line and removal of larger levels. |
| 26. Critical measures | 35 | — | Recursive partial quotients, sparse intersections for zero measure and mass transference for infinite measure. |

## Three places where applying the formal statements needs care

1. **Epoch weights.** Restrict to one deterministic residue class with divergent total weight and drop the finite exceptional prefix. Reindex its epochs by the natural numbers. With the paper's notation, supply $b_l=c_7 b_l^*$, $A=C_7/c_7$ and $r=\exp(-c_9)$. The upper bound drops the information test. The lower bound keeps it. The independence hypothesis is for the complements of the whole epoch events. Independence within a single epoch is unnecessary.
2. **Cycle errors.** The lower survival product uses the smaller barrier and the larger deterministic collection of cycles. Its squared terms occur in the lower bound. The upper product uses the larger barrier and the smaller collection. The inputs called $p$ and $q$ in Lean may therefore have different index sets. The additive failure probability must be negligible after multiplication by $e^Q$.
3. **Rotation cutoff.** Feed Lean the weight at $j+1$ with $j$ starting at zero. For $m=\lfloor\min(U,d_i^{-2})\rfloor$ and $n=\lfloor U\rfloor$, put $t=a'd_i^2$ and $a=a'$. If $d_i=0$ set $m=n$ explicitly. If $m<n$, then $d_i^{-2}\ge4$ implies $tm\ge a'/2$. The weights are decreasing for the entire required range $0\le\delta<1/2$, including the harmonic case.
