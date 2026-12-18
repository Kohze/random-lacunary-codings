# Energy estimates for irregular precision

Analytic addendum 6, 18 December 2026. Robin Gounder and Samuel Schmidt.

## Main result and scope

The main result is Theorem 28 in Section 30 of Filter-Energy.pdf. Its Lean name is Irregular.RowModel.convergence in application/UniformApplication.lean. It proves absolute continuity of the joint physical law and, for almost every report, conditional absolute continuity, completed-tail triviality and convergence in total variation of the suffix laws. Version 6 constructs the filter chains, matched tests, energy bounds, opening laws and all restarted experiments from finite channel rows, independent identically distributed positive scales with a bounded density on a compact positive interval, finite readouts and an independent compactly supported initial log point. The observed set is deterministic. The result takes the Gaussian series and coupling hypotheses as inputs.

This is a partial formalization of the manuscript. The principal missing convergence step is a single joint realization satisfying the copy and endpoint conditions in Section 27. The positive branch and recovery still require separate work. The internal checks do not establish novelty or external peer review.

## Where to start

- application/UniformApplication.lean constructs each starting density from the fixed first smoothing followed by the successive selected log kernels. The finite first readout gives a finite bound that can depend on that partition. All later convolutions contract it. The date count bounds the radii, the block prices and the class counts under one envelope, independently of the restart. RowModel.construct produces the family and proves StartsBounded. RowModel.convergence applies this family to the actual law.
- application/ModelApplication.lean constructs reports and blocks from a common scale density, a finite half-open partition, stochastic rows, full-support mixture, and finite readouts defined on all real inputs. It proves calibration and matches both transition types, and constructs a finite class cover with the totalized log convention.
- application/PhysicalApplication.lean defines the physical channel on every date, including earlier observations. It checks the phase split, the reference tilt, zero row weights, equality on joint suffix events and transfer of safety. MatchesRows.convergence is the intermediate theorem for a supplied restart family.
- Keep the same global set of hidden dates at every restart. At a revealed interior step retain the raw fresh multiplier in the likelihood even off support. Use the log of the independent initial point for the prior. A deterministic mask can be encoded by an existing letter, with a point reference law at masked dates including index zero. The schedule is known. Choose a pointwise extension of each readout to invalid inputs and use the same extension in the side map. The side may be any measurable function unchanged by single-coordinate replacements within each retained readout fiber.

- application/RawApplication.lean uses the raw multiplier stream, an independent initial log point, and the physical first reset. Letters before that reset are generated from their reference laws. Theorem first_event transfers only events invariant on each first fiber at fixed post-reset coordinate. Theorem raw_from_scores passes the cap comparison through that equality. Theorem raw_ac constructs the conditional kernel of the projected law and derives all three conclusions for its conditional laws. Theorem raw_thinned_ac combines this with the Gaussian series and thinning.
- The intended direct application starts at the first retained reset with offset zero. Earlier hidden increments cannot simply be absorbed into a new independent prior when their reports are part of the side information. The raw realization on the coupling space is an assumption.
- compatibility/RestoreLegal.lean proves absolute continuity after any almost surely finite set of legal letter changes under a joint realization with common side data. The second lemma transfers the conditional conclusions to a measurable projection of the side. Neither lemma constructs the realization.

- ChainAC.lean uses the actual product experiment and finite-event bounds. The probability of each letter is its reference mass times its calibrated likelihood. The seed is a density conditional on scales, with mass one almost surely. The kernel uses independent conditional letters on the full infinite stream. The side must respect each hidden multiplier fiber.
- application/RestartApplication.lean removes the per-restart suffix-law and error-limit hypotheses in ChainAC. Restarts gives the precise shifted local data. StartsBounded bounds matched opening tests. SafeEventually is a path condition on the original joint experiment. Theorem absolute_continuity handles the actual projected law and proves legal support. The more general suffix_absolute_continuity needs legal support for the target law and equality after deleting one fixed finite prefix.
- application/GaussianApplication.lean uses version 8 of Gaussian score tests for irregular precision. Aligns matches the rounded charges after a fixed offset. The proof from_scores transfers eventual caps and scale growth across a measure-preserving realization. Theorem gaussian_absolute_continuity uses the copy couplings. The final theorem applies thinning_iff, uses clipped logs for revealed scales off support, and needs the realized one-letter log identities. The raw fresh multiplier is retained inside the local likelihood. The independent cover_visible, range_linear and range_polynomial lemmas justify the finite class estimate under a uniform log bound and nonnegative fees.
- The offset is a fixed number of initial blocks. It is independent of the thinning procedure. The formalism covers zero reference masses by restricting to legal letters. Since Lean assigns log 0 = 0, the gate comparison on vanishing products is an equality of weighted integrands only.

- application/SeedApplication.lean constructs an Incoming density by convolving the selected first log kernel with any compactly supported prior, even an atom. It proves normalization, finite energy, a support bound and the bounded-test law on every fiber, including null fibers. It does not assert that this prior is independent of the first reset in the manuscript model.

## Formal statements

All declarations below are in the Irregular namespace.

- BinEnergy.lean proves total_bin_energy. This bounds the sum of the bin probabilities times their squared conditional density norms, including null bins. Interpreting it as an expectation requires the actual partition and a normalized input density.
- ResetEnergy.lean proves reset_contraction for convolution against any probability measure on the real line.
- OneCopy.lean proves letter_one_copy and one_copy_energy from one-letter nonnegativity, integrability and the upper bound of one on each reference mean. CutEnergy.lean implements a product cutoff at every prefix. ClassBounds.lean proves cap_iff and capped_class_bounds with the actual and fixed-class cutoffs imposed together. For total mass without a fixed-class constraint, use cut_energy directly.
- SampledEnergy.lean and BandEnergy.lean prove a finite-band Fourier bound by Parseval on an interval followed by integration over frequency shifts. ModeEnergy.lean allows both signs of the nonzero frequency. HarmonicEnergy.lean uses weighted Cauchy–Schwarz. WaveResponse.lean and WaveLimit.lean justify both dominated limits. DecayWeight.lean and DecayEstimate.lean turn first-order coefficient decay into a summable bound.
- Dilation, ResidualCoeff, ResidualEnergy and ResponseFatou prove the mean-square limit. The route from channel_kernel through label_oscillation uses Parseval and Fatou. It does not assume a trigonometric approximation for the channel. LabelPartition requires a pointwise half-open partition and an actual label map. The separate earlier result log_oscillation retains its approximation hypotheses.
- ChannelKernel and LogBins cover a centered likelihood, a fresh positive multiplier and an independently averaged reset bin in log coordinates. The estimate uses a direct convolution bound at low scales. ClassHistory and FreshLetter apply this to the two simultaneous prefix caps and average over the next reference letter. The sum in fresh_letter_average uses the supplied weights. Probability interpretation requires that they are the actual masses.
- CutUpdate and ClassSpread compare the true terminal restriction with the online filter. The integer in finalClass is the one from the masked model in the manuscript. It subtracts the positive part of the visible scale minus the reset fee, before maximizing and rounding. The older full-observation proof uses a different integer.
- BlockSquare and CompleteClass prove the quadratic cost for a common underlying measure with given start and increment bounds. In the stronger product experiment, PrefixCancel proves measure preservation of independent one-coordinate resampling, OnlinePath proves the earlier profile is unchanged, and LetterCancel and ClassCancel prove the cross term is nonpositive. This uses neither conditioning on a terminal class nor independence between increments.
- LinearBlock proves linear accumulation of squared innovation costs. The normalized sharpness example linear_block_sharp attains equality for the abstract recurrence. It does not construct a fixed channel. StartBound, RandomSpread, ClassMajorant and ProductBlock derive an integrable bound from the incoming energy. Theorem product_block still needs an upper bound on the squared innovation integrals, together with its stated measurability, product-law, kernel and likelihood hypotheses. The proof derives integrability before using the numerical bound.
- StreamBlock.lean proves stream_block. For two independent streams with adapted inputs, successor readout and the specified likelihood representation, the formal calculation supplies the joint innovation bounds in ProductBlock. TripleRefresh proves independent resampling of the two multipliers and current letter. CutPast checks the earlier data are unchanged. FreshReadout requires coverage of the letters and bins, matches their weights and uses the multiplier law with density on the integration interval. StreamIdentity and StreamBound identify and bound the innovation integral. The deterministic FreshBound hypothesis has its separate interval-channel proof in channel_fresh_bound.
- BlockApplication.lean proves three additional results. The bounded-test identity posterior_bin includes zero bins. Splicing two independent reference words at a fixed date preserves the law by splice_preserves. With measurable nonnegative costs and integrable bounds, integrate_history then averages an inequality proved at a frozen earlier word.

- FilterData through FilterChain define the actual recursion of the profiles for every integer word. Incoming densities may depend on strictly earlier letters. FilterAdvance constructs the next profile, including its support, square integrability and past dependence. FilterIteration and HistoryTransfer pay the linear cost at each block.
- ProfileCover through TotalProfile construct the sum at the current cap. EnergyDecay establishes the cancellation and the bound with logarithmic overhead. All previous integer histories may overlap at the same coordinate.
- PairRefresh, Reading, ChainInnovation and ChainTail derive estimates for a specified response using exact or finite readout. A test unrelated to the chain cannot be used for an actual mass change. ReportAverage, SpreadTest and ResetIdentity give the centered test identity on the actual fiber, including zero bins. Startup proves a separate first-step estimate.
- MatchedMass, MatchedBound, UniformChain and OpeningBound are now core files. The tests specify the actual transitions. TotalTransition, RetentionRecursion and RecordBound implement the finite sum over integer words and the comparison against before-rejection changes.
- PairReset, ReportSystem, ReportsStep and HistoryLaw translate successive hidden multipliers in bounded tests invariant under within-bin replacements. LiveRecord, TraceSum and RetainedIdentity select the realized terminal word. SeedTilt through ChainExperiment give the probability law and live_event identity. ExperimentBound and ObservableSuffix prove the comparison for any finite observable cylinder.
- compatibility/LatentFilter.lean is a separate optional implication for the older pathFilter route. The new main proof does not depend on it.

## Controls and remaining work

Fixing data before drawing the tested reference letter is essential. For a fair bit, a likelihood twice the heads indicator, input equal to the heads indicator and cap two, the true squared output has expectation two. Using the fixed-input estimate with that anticipative input would give one. Also, disjoint bins of bounded cardinality may be empty. A bin sum then cannot stand for the full reset expectation.

Theorem 12 uses the chain's own before-rejection mass. At a zero bin an old mass of one can drop to zero despite a zero centered response. This is why mass_identification is almost sure. Separate summability for each restart allows a moving unit spike. The common envelope rules this out.

A suffix event can read the whole later letter stream, but it must respect each skipped report at fixed restarted coordinate. The finite-grid experiment in controls.py deliberately violates this condition. Even matching side and letter marginals separately allows different dependence, so the suffix match must be joint. The controls also check the direction of the charge comparison and the effect of a forbidden prefix.

The physical controls check rational products for consecutive hidden dates, a double-counting failure, a zero fresh multiplier and a deterministic mask with null letters. The binary channel example in Section 10 is a hand calculation. The checks in controls.py cover the exact normalized recurrence, the anticipative failure, a swapped readout, the nonzero energy bounds and the factor of nine from flipping a shared bit. Composite midpoint estimates are numerical diagnostics. Reproduce them with Python 3 using the following command.

    python controls.py

## Reproduction

The pins are Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. With elan, Python 3.10 or newer and Git installed, run the following in the extracted directory.

    lake update
    lake exe cache get
    python replay.py --jobs 2

For an already cached Mathlib checkout use the following command with its actual path.

    python replay.py --mathlib "C:\path\to\mathlib4" --jobs 2

For the restart application run the following from this directory after Lake setup.

    python check_application.py
    python check_seed.py
    python check_bins.py

The separate Gaussian proof requires the companion version 8 sources. Keep the two original projects in separate roots, since both have an Audit module. Use the following commands from this directory with an extracted Lean-v8 sibling and an unused output directory. The join verifies both manifests and the nine identical shared modules. The merged project contains 316 proof modules and 884 distinct named statements. Its full replay is optional for checking the application.

    python join_proofs.py ../Lean-v8 ../Combined
    cd ../Combined
    lake update
    lake exe cache get
    python replay.py --jobs 2
    cd ../Filter-Energy-v6
    python check_uniform.py ../Combined

The uniform checker recompiles and kernel-replays the seven applications in order. For only the first five, use python check_physical.py ../Combined. For the first six, use python check_model.py ../Combined. The earlier check_raw.py recompiles the restart, Gaussian and seed modules in a temporary directory and then checks RawApplication. For just the Gaussian and restart modules use python check_gaussian.py ../Combined.

For the restoration lemmas and optional latent-filter implication, first set up Lake in the Lean-v8 root, then run the following command from this addendum.

    python check_restore.py ../Lean-v8
    python check_link.py ../Lean-v8

## Verification records

- application/BinApplication.lean independently proves the averaged discrepancy in Section 31. Run check_bins.py separately. Its log bins.txt checks twelve names. The first seven repeat the BandLaw lemmas from ModelApplication and five are additional. The bin module is a separate build target and must not be imported alongside ModelApplication. This estimate alone does not construct any coupled random variables.
- application/uniform.txt records the seven-module run with 185 statements. It covers the 88 previous results, 36 physical-channel statements, 35 local model results and 26 uniform construction results. The separate physical.txt and model.txt are earlier runs through the first five and six modules respectively. Version 6 retains the earlier core checks and compatibility records. All counts include helpers.
- application/raw.txt checks the same 74 earlier application statements plus 14 direct-experiment results. compatibility/restore.txt checks the two restoration lemmas. Version 5 reuses unchanged version 4 core sources and its clean replay log. The direct application and restoration runs were performed separately.

- verification.txt records the clean recompilation and individual kernel replays for 146 core proof modules and the Audit module with 343 public theorem and lemma declarations. Of these statements 28 also occur in version 8. Only propext, Classical.choice and Quot.sound are permitted.
- application/verification.txt records the separate check for 42 restart results. application/gaussian.txt rechecks those and then verifies 20 Gaussian application results. application/seed.txt records 12 seed results. compatibility/link.txt records one optional filter implication. Counts include helpers and do not count the restart results twice.
- compatibility/Combined.lean and Combined.txt give the combined import inventory and recorded axiom outputs. The joint inventory excludes the applications. The separate application and compatibility checks used matching precompiled imports with the same pinned Mathlib checkout. The checkers support --imports and --mathlib for that mode. The ordinary commands above require no local development paths.
- SHA256SUMS lists the contents of this distribution, excluding itself. AI tools assisted with programming, proof development, writing and adversarial review.
