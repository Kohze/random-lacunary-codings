# Gaussian score tests for irregular precision

**Version 8 · 18 December 2026**  
Companion to Robin Gounder and Samuel Schmidt, *Information recovery with irregular precision in random lacunary codings*. This is a partial formalization. None of manuscript Theorems 8, 10 and 11 is fully proved in this archive.

## What changed

Version 8 replaces the marginal separation test in the coding application. Its report-dependent grids are tested on the joint law. It gives an exact thinning theorem, controls the actual revealed scale under this thinning, and proves conditional comparison from retained-path integral identities and summable innovation estimates. The comparison permits measurable projection from enlarged reports. The verification covers conditional implications. It does not construct the filter or the candidate grids.

Version 7 added a joint measure comparison, projection to conditional laws at fixed reports, and suffix variation. Its event-by-event finiteFilter premise can follow from a preexisting suffix bound. The entry point in version 8 requires one family of retained densities on the actual coupling space, common to all tests and horizons at each restart. Its inequalities still allow dependence on future letters. They must be proved for the actual online filter without assuming the desired comparison.

Version 6 derives the rounded budget inequality on every late prefix and the retained score after trimming, conditional on the explicit joint law in Section 5 of the supplement. It also counts a dependent family of meshes and proves a conditional suffix singularity test. The net coverage assumption is substantial. It is the place where the phase geometry for the actual coding process still has to be supplied.

Version 5 established the Gaussian occupied-cell criterion and stability for the full parameter range of manuscript Theorem 10. It retains both Gaussian streams, including the part of the scale walk before the current block. It gives a sufficient explicit band cutoff. No Brownian path extension is needed.

Version 4 proved a full Gaussian series test for a critical half-density model and gives two observation masks with identical block totals and opposite full Gaussian classifications. A triangular perturbation replaces the nested plateaus in the manuscript. The proof covers all previous long-block profits and all eligible windows. No assumption of independent events across blocks is needed. The constants below are sufficient and have not been optimized.

Version 3 added sharpness at the universal discrepancy scale. A single fixed report schedule works for every diverging allowance A, even when A is nonmonotone. Both masks have density one half. Their count gap is little-o of both sqrt(t) and A(t) sqrt(t/log log t), yet their Gaussian series have opposite convergence behavior.

Version 2 derived these estimates from independent Gaussian increments and the actual deterministic schedule. The final statements in MaskedSeries.lean use the product of standard normal laws. They have no free covariance, summability, multiplicity or scale hypotheses. For the iid branch a separate theorem reduces the path approximation to a joint law with specific local error estimates. Constructing that joint law from the coding model remains open.

Start with note/Gaussian-Score-Tests.pdf for the mathematical supplement. The theorem numbers in that supplement are local. The original draft is included unchanged in note/ for comparison. All Lean names below are in the namespace Irregular.

| Lean statement | Scope |
| --- | --- |
| copied_filter_and_tickets | Conditional on the copy and endpoint hypotheses, the convergence branch gives the rounded negative margin at every late prefix. The divergence branch survives any fixed initial deletion, the prescribed trimming, and the loss of sparse segments. |
| copied_report_separation | If the measurable report-dependent tests cover every sufficiently late retained score, divergence implies singularity for almost every report at the specified suffix. For all suffixes apply the result countably many times. |
| kept_mass, thinning_iff, sparse_date_count | Exact identification of summands after greedy thinning. The retained dates obey an explicit logarithmic count bound. |
| thinned_conditional_comparison | Conditional on the iid copy hypotheses, measurable and bounded actual scale increments, legal letter paths, the projected joint law and pathFilter, convergence gives conditional domination, completed-tail triviality and vanishing suffix variation. |
| ac_suffix_variation | Under absolute continuity with respect to an independent product law, the supremum over measurable suffix events of the probability difference tends to zero. |
| mesh_paths_epoch, mesh_series | Count reverse paths with dependent centers and pay for all choices with half the remaining margin. |
| occupied_criterion, occupied_stability | Arbitrary c > 0, 0 < γ < χ < I, v ≥ 0, τ > 0 and g(j) = γj, with eventual quadratic resets and the critical rough envelope. For each sufficiently large fixed K, the occupied series and the entire score series converge together. Any constant multiple of the critical discrepancy is allowed. |
| full_equal_totals_sharpness | One calendar, fixed before the diverging allowance A. Counts agree at every reset and every block end. Their gap is little-o of sqrt(t) and of A(t) sqrt(t)/r(t), where r(t) = sqrt(log log log t). Opposite convergence holds for the complete Gaussian score series. |
| full_rough_criterion, full_rough_stability | For v = 0, I = 4τ, χ = 2τ, γ = τ, θ = 1/2 and eventual s(i+1) = floor(s(i)^2/(64 log i)), the full series is equivalent to the occupied-cell test for any fixed K ≥ 10^8 and the count envelope 129 sqrt(t) r(t). Discrepancies of order sqrt(t)/r(t) preserve classification. |
| gaussian_clock_hit | Two-sided comparison for arbitrary real thresholds on a finite Gaussian variance clock, with a uniform bound on log-clock diameter. |
| rough_block_test | Late crossing comparison with nonzero information noise and errors up to s^(2/3), subject to explicit geometry and count bounds. |
| masked_gaussian_alternative | For any strictly increasing sequence of positive integer resets, arbitrary deterministic observation mask, arbitrary report costs and positive scale noise, convergence gives eventual negative margins and divergence gives infinitely many positive selections. The series includes every nonempty eligible window, even when the index set is finite. |
| masked_mass_stability | Equivalence of convergence of the Gaussian positive-score series under the eventual count discrepancy of order sqrt(t/log log t), for nonnegative information drift. |
| masked_coupled_alternative | Same margin conclusions for cumulative paths coupled with error O(T^(11/25)) through time 2T almost surely on dyadic scales. |
| masked_copy_alternative | A conditional reduction for bounded independent copied streams. It derives the uniform error rates from summable mismatch probabilities and a local expected error bound on a common coupling. |
| sharp_gaussian_example, sharp_parameters | The two little-o bounds and opposite series behavior with a fixed admissible calendar. The resets are 2^k+1, with I = log 2, v = 0, χ = I/4, τ = sqrt(1/12), δ = 1/1024 and g(j) = min(log j, j I/8). |
| dyadic_mass_sharpness, target_series_iff | A family of dyadic calendars with rounded prefix counts. The endpoint test determines convergence of the full score series. |
| drift_test | Two sufficient deterministic tests with opposite linear margins. No boundary equivalence is claimed. |
| subcritical_mass, zero_density_mass, terminal_excess_mass | Convergence when the information drift stays linearly below the scale drift, the zero-density case with positive scale drift, and divergence from a terminal prefix with fixed positive excess infinitely often. |

These are conclusions about the Gaussian series and margins. No theorem here recovers the hidden point from the output. No priority claim follows from local verification.

## How to inspect the proof

1. Read ResetBlocks.lean, ResetSchedule.lean and ResetSeries.lean for the exact long blocks, windows, report values, finite cases and reindexing. Physical dates begin at one. Resets are indexed from zero. The observation count ignores zero.
2. In CanonicalWalk.lean the two walks use even and odd coordinates. StreamConcrete.lean splits off the fresh increment from the odd coordinates. Earlier events may use both streams up to a deterministic cutoff. The even stream can include unused increments when the observation clock runs slowly.
3. PathBound.lean, ScalarEnergy.lean, Tensor.lean, Cube.lean and MixedCov.lean derive the variance and covariance estimates. StreamSlope.lean and StreamCov.lean specialize them to the score, and StreamAlternative.lean supplies them to the second moment argument in ScoreTest.lean. ScheduledWalk.lean removes the joint and marginal representation hypotheses.
4. UniformClock.lean derives both exceptional-event summability and the deterministic charge from dyadic geometry and increment laws. JointSeries.lean supplies those laws for the residual paths. This covers repeated and skipped dyadic epochs.
5. LinearError.lean through DriftControl.lean compare the random score to the score with both noises set to zero. The latter can differ from the expected score.
6. CopyTransfer.lean contains the iid reduction. The full pieces are (T+kL,T+(k+1)L] with L the ceiling of T^(17/20). This differs from the draft's near-equal subdivision. The remaining short piece uses only a fluctuation estimate. Each absolute endpoint error must have mean at most K(l+1)T^(17/80) on this grid. This is a hypothesis. EndpointCoupling contains independence of the real copies within each stream. It does not impose independence between a copy and its Gaussian companion.
7. SharpExample.lean gives the fixed parameters and tightens both bounds with the smaller allowance min(sqrt(A), (log log t)^(1/4)). SparseGroups.lean through TargetGap.lean construct the heights. EndpointTest.lean compares endpoint tests with the full score. In the convergence direction an almost sure polynomial bound for all earlier profits suffices to exclude the positive margins. The proof does not require the earlier profits to vanish.
8. ClockCells.lean combines a second moment estimate on one representative per occupied cell with the first-crossing bound. BlockCells.lean and RoughTest.lean handle two walks and the error in the variance clock.
9. PreviousProfit.lean and HistoryBridge.lean retain the entire history. The upper bound on older profits uses telescoping. The lower bound uses the preceding endpoint, where the uncentered count cancels. FullRough.lean combines this with the block-event test and the summable early crossing bound.
10. SpikeMask.lean realizes triangular counts with steps zero or one. SpikeSeries.lean bounds the cost of the whole late band by a single target tail in both directions. EqualTotals.lean applies the group construction. FullRough.lean connects it to the full score.
11. OccupiedCriterion.lean is the entry point for the general result. GeneralProfit.lean bounds the total history error except on a summable sequence of events. GeneralDate.lean and GeneralEarly.lean separately control the early drift and the Gaussian maximum. GeneralBridge.lean uses the two signs of a deterministic barrier error, the union bound over eligible windows in one direction, and the almost sure score alternative in the other.
12. CodingReduction.lean collects the conditional implications. The all-prefix induction is in CapTransient.lean. The starting excess must be fixed before increasing the cutoff. TrimSelection.lean retains the terminal slab even if the terminal letters are dropped. LetterGrid.lean isolates the coverage requirement. A count alone cannot guarantee coverage. The old copied_suffix_test concerns marginal laws only and is unsuitable for the report-dependent coding argument.
13. ReportGrid.lean disintegrates the limsup of observable wins. ReportSeparation.lean keeps the copy hypotheses on the unconditional space. Conditioning the entire coupling would wrongly require independent Gaussian increments after fixing the reports.
14. SparseResets.lean, KeptBlocks.lean, ThinMass.lean and SparseCount.lean give a greedy alternative to the annuli in the manuscript. RevealedScale.lean omits exactly the retained dates from the sum.
15. PathFilter.lean uses a common sequence of densities and the restarted true-path cap. ProjectedFilter.lean transfers the resulting joint domination through a measurable change of reports. ThinnedComparison.lean is the final convergence entry point. The variation in SuffixVariation.lean uses the supremum over events convention.

The hand calculation on page 4 is illustrated by the exact arithmetic script in note/controls.py. Run it with Python assertions enabled. The recorded output covers finite controls and does not establish the asymptotic claims. The example fixes the mask and changes report precision. Theorem 11's sharpness direction fixes the report schedule and changes the observation mask.

The additional test note/report_controls.py compares all eligible windows and lists of past profits for 4,096 finite schedules, including exact threshold equalities. It also illustrates why letter marginals alone cannot show conditional singularity. Run both checks with Python 3.10 or newer.

## Remaining obligations in the manuscript

- Theorem 8 requires the original coding process, simultaneous approximation of its two paths, proof of the retained-path identities and analytic bounds for its filter, construction of measurable covering likelihood nets, and posterior recovery and uniqueness. The conditional-law statements require the specified joint distribution. The hidden Markov approximation is still open.
- Theorem 10 has a checked Gaussian criterion, stability proof and sharpness construction. Its conclusions about coding still require Theorem 8. The adjacent numerical illustration in the manuscript uses different multiplier variance. A model for the new parameters is described on page 10.
- Theorem 11 still needs the bridge to the coding classification. Both stability and sharpness are proved for the Gaussian series. The sharpness example permits unequal block totals.

## Reproduce

Install Python 3.10 or newer, Git and elan, and run the following in the extracted project directory with normal Mathlib setup. The initial installation needs network access.

    lake update
    lake exe cache get
    python replay.py --jobs 2

For transitive kernel replay of every import, replace the last line with the following command.

    python replay.py --jobs 2 --fresh

With a precompiled Mathlib checkout at the pinned revision, skip lake update and cache installation and use the following form, replacing the example path.

    python replay.py --mathlib "C:\path\to\mathlib4" --jobs 2 --fresh

The replay script checks the Mathlib Git revision and Lean version. It compiles the local sources in a fresh temporary directory, treats warnings as errors, checks the list of public declarations against Audit.lean, inspects each axiom report, invokes leanchecker and checks for source changes. The default leanchecker mode replays the project modules using the installed dependency environment. The --fresh mode replays the transitive closure from the audit module. Ordinary lake build is also available but omits several of these checks.

## Evidence

The build contains 179 proof modules and Audit.lean. The 569 public theorem and lemma declarations include helpers. This count does not estimate the fraction of the paper verified. The list in Audit.lean and the axiom report in verification.txt cover all public named theorems and lemmas. The allowed axioms are propext, Classical.choice and Quot.sound. The default replay uses precompiled Mathlib dependencies. A second log, fresh-verification.txt, records a separate clean compilation and --fresh replay from Audit including transitive imports. Both runs use Lean's own checker.

MaskedAC.lean builds on the authors' earlier work on finite changes and cylinder estimates. AI tools assisted with proof development, programming, review and writing. This is an internal research artifact. Technical checks do not constitute external peer review.
