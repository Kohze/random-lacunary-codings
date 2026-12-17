# Public dependencies of the two branches

[Trace.lean](Trace.lean) starts at each branch theorem and follows constants used in declaration bodies, including proof terms, within the project namespace. The [review script](review.py) intersects this traversal with the 80 public results in [Audit.lean](lean/Audit.lean). Reaching a result is evidence of use. These counts do not measure difficulty or prove logical necessity.

The 33 proof modules include nine unchanged from revision 5, with 17 public results, and 24 further modules with 63 results. The audit module is compiled separately. The convergent branch reaches 30 public results, the divergent branch 32. The eight shared results are counted once in the union of 54. Each count includes its root. The remaining 26 results are checked separately and appear in neither trace. The [transcript](review-log.txt) lists the exact sets.

C and D mark the convergent and divergent branches. Source links point to the declaration line.

| Public result in Lacunary | C | D | Source | First package |
| --- | :---: | :---: | --- | --- |
| [`passing_borel`](lean/CandidateTests.lean#L25) | — | ✓ | CandidateTests | Supplement 1 |
| [`passing_invariant`](lean/CandidateTests.lean#L29) | — | ✓ | CandidateTests | Supplement 1 |
| [`recovery_from_two_tests`](lean/CandidateTests.lean#L54) | — | ✓ | CandidateTests | Supplement 1 |
| [`singular_candidate_record`](lean/CandidateTests.lean#L79) | — | ✓ | CandidateTests | Supplement 1 |
| [`rare_failures`](lean/CapControl.lean#L10) | ✓ | — | CapControl | Supplement 1 |
| [`suffix_limit_from_cap`](lean/CapControl.lean#L38) | ✓ | — | CapControl | Supplement 1 |
| [`horizon_early`](lean/Competitors.lean#L48) | — | ✓ | Competitors | Supplement 1 |
| [`horizon_exclusion`](lean/Competitors.lean#L56) | — | ✓ | Competitors | Supplement 1 |
| [`horizon_separated`](lean/Competitors.lean#L82) | — | ✓ | Competitors | Supplement 1 |
| [`marked_likelihood_cap`](lean/ConvergenceBranch.lean#L13) | ✓ | — | ConvergenceBranch | Supplement 1 |
| [`precision_ac_at_bins`](lean/ConvergenceBranch.lean#L31) | ✓ | — | ConvergenceBranch | Supplement 1 |
| [`cycle_product_bounds`](lean/CycleError.lean#L20) | — | — | CycleError | v5 |
| [`avoidance_relative_error`](lean/CycleError.lean#L40) | — | — | CycleError | v5 |
| [`cylinder_variation`](lean/CylinderLimit.lean#L20) | ✓ | — | CylinderLimit | Supplement 1 |
| [`harris_lower`](lean/EndpointJoint.lean#L90) | — | — | EndpointJoint | Supplement 1 |
| [`endpoint_joint`](lean/EndpointJoint.lean#L106) | — | — | EndpointJoint | Supplement 1 |
| [`infinitely_many_epochs`](lean/Epochs.lean#L14) | — | ✓ | Epochs | v5 |
| [`measurableSet_finiteChangeSat`](lean/FiniteChanges.lean#L38) | ✓ | — | FiniteChanges | Supplement 1 |
| [`finiteChangeSat_null`](lean/FiniteChanges.lean#L53) | ✓ | — | FiniteChanges | Supplement 1 |
| [`finiteChange_ac`](lean/FiniteChanges.lean#L109) | ✓ | — | FiniteChanges | Supplement 1 |
| [`finiteChange_singular`](lean/FiniteChanges.lean#L125) | — | — | FiniteChanges | Supplement 1 |
| [`finite_likelihood_variation`](lean/FiniteLikelihood.lean#L42) | ✓ | — | FiniteLikelihood | Supplement 1 |
| [`inverse_budget_limit`](lean/FiniteLikelihood.lean#L68) | ✓ | — | FiniteLikelihood | Supplement 1 |
| [`grid_gaussian_bounds`](lean/GridBound.lean#L66) | — | — | GridBound | v5 |
| [`perturbed_grid_gaussian_bounds`](lean/GridBound.lean#L84) | — | — | GridBound | v5 |
| [`logWindow_derivative`](lean/GridOscillation.lean#L13) | ✓ | ✓ | GridOscillation | Supplement 1 |
| [`logWindow_oscillation`](lean/GridOscillation.lean#L32) | — | — | GridOscillation | Supplement 1 |
| [`logWindow_grid_iff`](lean/GridOscillation.lean#L54) | — | — | GridOscillation | Supplement 1 |
| [`harmonic_mean`](lean/Harmonics.lean#L13) | — | — | Harmonics | v5 |
| [`modulation_mean`](lean/Harmonics.lean#L39) | — | — | Harmonics | v5 |
| [`freeze_amplitudes`](lean/Harmonics.lean#L69) | — | — | Harmonics | v5 |
| [`overlap_hazard_lower`](lean/HazardIntervals.lean#L24) | — | — | HazardIntervals | Supplement 1 |
| [`single_hazard_upper`](lean/HazardIntervals.lean#L41) | — | — | HazardIntervals | Supplement 1 |
| [`short_hazard_lower`](lean/HazardIntervals.lean#L54) | — | — | HazardIntervals | Supplement 1 |
| [`hazard_shift_bounds`](lean/HazardIntervals.lean#L80) | — | — | HazardIntervals | Supplement 1 |
| [`independent_block_events`](lean/IncrementBlocks.lean#L13) | — | ✓ | IncrementBlocks | Supplement 1 |
| [`independent_residue_epochs`](lean/IncrementBlocks.lean#L48) | — | ✓ | IncrementBlocks | Supplement 1 |
| [`integral_convergence_branch`](lean/IntegralConvergence.lean#L44) | ✓ | — | IntegralConvergence | Supplement 1 |
| [`integral_divergence_branch`](lean/IntegralDivergence.lean#L45) | — | ✓ | IntegralDivergence | Supplement 1 |
| [`epoch_integral_iff`](lean/IntegralEpochs.lean#L20) | ✓ | ✓ | IntegralEpochs | Supplement 1 |
| [`epoch_grid_iff`](lean/IntegralEpochs.lean#L81) | ✓ | ✓ | IntegralEpochs | Supplement 1 |
| [`relative_survival_limit`](lean/NormalizedCycles.lean#L9) | — | — | NormalizedCycles | Supplement 1 |
| [`uniform_survival_bounds`](lean/NormalizedCycles.lean#L34) | — | — | NormalizedCycles | Supplement 1 |
| [`windowMean_continuous`](lean/Oscillation.lean#L24) | — | — | Oscillation | v5 |
| [`windowMean_error`](lean/Oscillation.lean#L62) | — | — | Oscillation | v5 |
| [`oscillatory_test`](lean/Oscillation.lean#L104) | — | — | Oscillation | v5 |
| [`overlapping_windows`](lean/OverlappingWindows.lean#L32) | — | ✓ | OverlappingWindows | v5 |
| [`critical_integrability`](lean/PrecisionTest.lean#L25) | — | — | PrecisionTest | v5 |
| [`precision_convergence`](lean/PrecisionWindows.lean#L34) | ✓ | — | PrecisionWindows | Supplement 1 |
| [`precision_divergence`](lean/PrecisionWindows.lean#L68) | — | ✓ | PrecisionWindows | Supplement 1 |
| [`late_crossings_at_parameters`](lean/RecoveryBranch.lean#L15) | — | ✓ | RecoveryBranch | Supplement 1 |
| [`fixed_bin_recovery`](lean/RecoveryBranch.lean#L56) | — | ✓ | RecoveryBranch | Supplement 1 |
| [`divergent_residue`](lean/ResidueEpochs.lean#L10) | — | ✓ | ResidueEpochs | Supplement 1 |
| [`infinitely_many_residue_epochs`](lean/ResidueEpochs.lean#L45) | — | ✓ | ResidueEpochs | Supplement 1 |
| [`rotation_cutoff`](lean/RotationCutoff.lean#L10) | — | — | RotationCutoff | v5 |
| [`stopped_likelihood_bound`](lean/StoppedLikelihood.lean#L12) | ✓ | — | StoppedLikelihood | Supplement 1 |
| [`stopped_likelihood_le`](lean/StoppedLikelihood.lean#L49) | ✓ | — | StoppedLikelihood | Supplement 1 |
| [`stopped_likelihood_restoration`](lean/StoppedLikelihood.lean#L63) | ✓ | — | StoppedLikelihood | Supplement 1 |
| [`mixture_ac`](lean/SuffixAC.lean#L10) | ✓ | — | SuffixAC | Supplement 1 |
| [`finiteChangeSat_suffix`](lean/SuffixAC.lean#L23) | ✓ | — | SuffixAC | Supplement 1 |
| [`ac_of_suffix_bound`](lean/SuffixAC.lean#L43) | ✓ | — | SuffixAC | Supplement 1 |
| [`ac_of_suffix_tv`](lean/SuffixAC.lean#L76) | ✓ | — | SuffixAC | Supplement 1 |
| [`suffix_tv_of_ac`](lean/SuffixLimit.lean#L45) | ✓ | — | SuffixLimit | Supplement 1 |
| [`posterior_ball_bound`](lean/Support.lean#L9) | — | — | Support | v5 |
| [`assigned_affinity`](lean/Support.lean#L21) | — | — | Support | v5 |
| [`enlarged_contraction`](lean/Support.lean#L35) | — | — | Support | v5 |
| [`conditional_decoder`](lean/TailDecoder.lean#L14) | — | ✓ | TailDecoder | Supplement 1 |
| [`tail_decoder`](lean/TailDecoder.lean#L38) | — | ✓ | TailDecoder | Supplement 1 |
| [`invariant_mem_tail`](lean/TailZero.lean#L12) | ✓ | ✓ | TailZero | Supplement 1 |
| [`mem_tail_iff_invariant`](lean/TailZero.lean#L35) | ✓ | ✓ | TailZero | Supplement 1 |
| [`invariant_zero_one`](lean/TailZero.lean#L62) | ✓ | ✓ | TailZero | Supplement 1 |
| [`tail_sections_factor`](lean/TailZero.lean#L76) | — | ✓ | TailZero | Supplement 1 |
| [`tail_of_eventual_code`](lean/TailZero.lean#L108) | — | ✓ | TailZero | Supplement 1 |
| [`ac_invariant_zero_one`](lean/TailZero.lean#L125) | ✓ | — | TailZero | Supplement 1 |
| [`survival_upper`](lean/WindowBounds.lean#L9) | ✓ | ✓ | WindowBounds | Supplement 1 |
| [`survival_lower`](lean/WindowBounds.lean#L16) | — | ✓ | WindowBounds | Supplement 1 |
| [`overlap_upper`](lean/WindowBounds.lean#L23) | — | ✓ | WindowBounds | Supplement 1 |
| [`summable_probabilities`](lean/WindowBounds.lean#L33) | ✓ | ✓ | WindowBounds | Supplement 1 |
| [`eventually_all_windows`](lean/WindowBounds.lean#L38) | ✓ | — | WindowBounds | Supplement 1 |
| [`singular_from_tests`](lean/WindowBounds.lean#L56) | — | ✓ | WindowBounds | Supplement 1 |
