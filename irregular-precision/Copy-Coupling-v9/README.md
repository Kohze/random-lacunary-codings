# A Gaussian series test for irregularly observed random products

Robin Gounder and Samuel Schmidt · Vaionex Corporation · Samuel Schmidt also at Cornell University  
18 December 2026 · Lean supplement, version 9

## Main result

Theorems 9 and 13 in Masked-Gaussian-Series-Test.pdf give the two directions. The convergence declaration is Irregular.RowModel.physical_convergence in application/CouplingApplication.lean. Under the stated hypotheses it derives joint and almost-sure conditional absolute continuity, triviality of the completed output tail and convergence in total variation of the conditional suffix laws from summability of the Gaussian series for a fixed deterministic mask. It no longer takes a coupling, filter, transport or approximation estimate as an input.

Irregular.Rows.physical_divergence derives almost-sure conditional singularity on every suffix under divergence of the same series. It uses a diameter bound on every report fiber on the multiplier support and monotone reset precisions. The full bin sequence in [1] satisfies both sets of report assumptions when the specified count and mesh conditions hold. A single suffix cannot identify the corrected point on the strength of singularity alone.

## Key probability construction

Let m be the multiplier law with a bounded density on a compact positive interval. A measurable label function on the unit interval describes a finite half-open partition. Let p assign each label its interval length. At index j choose a measurable binning of the fresh multiplier with at most B(j+1)² possible values. At every incoming multiplier w the constructed kernel samples a triple (t,t′,i).

- The first marginal is m.
- The second and third coordinates jointly have law m × p.
- The failure event is that (bin(t), label(fract(wt))) differs from (bin(t′), i).
- Its probability is exactly half the sum of absolute differences of the corresponding joint bin-and-label masses.

For a log position s before a preceding scale x, use w = exp(s)x. With x drawn independently from m, the square of the averaged failure probability is at most C times the number of bins times exp(−s). The constant is independent of the choice and number of bins. This is a bound after averaging over x. There is no assertion of uniform small error at every fixed x.

Write νⱼ for the law of the initial log position plus j bounded independent increments of common positive mean χ. The initial position is bounded below almost surely. Averaging over νⱼ × m gives a summable sequence of failure probabilities. The proof bounds the jth term by the sum of the lower-tail probability νⱼ((−∞,χj/2)) and √(BC)(j+1) exp(−χj/4). A sub-Gaussian estimate bounds the first series after finitely many terms.

## Structure of the proof

1. FinitePair.weight assigns the overlap to the diagonal and independently couples the two residual masses after division by their common total. Equal laws are allowed. FinitePair.match_observations lifts this to a measurable kernel on the original two sample spaces by disintegrating graph laws. This recovers the complete marginals even when a label is null.
2. FinitePair.step uses the bin and phase label as one observation. BandLaw.discrepancy_eq converts the mass difference to the oscillatory integral in log coordinates. BandLaw.joint_error sums over the label partition while keeping a constant uniform in the binning.
3. BandLaw.phase_coupling proves the one-step law and error estimate together. FinitePair.averaged integrates against a random log position. BandLaw.summable_steps takes a summable lower-tail condition. FinitePair.growth_series verifies it for bounded independent increments, yielding BandLaw.steps_of_drift.

4. SequenceLaw.streams uses the Ionescu–Tulcea trajectory law and a finite-cylinder induction to verify independence within each projected sequence. The physical stream begins with the log of the initial point at coordinate zero. The copy has an unused draw there. The first physical multiplier and copied pair are independent at date one. At date j+2 the joint transition uses the product phase through j+1.
5. SequenceLaw.error_identity identifies each unconditional mismatch probability on the trajectory. BandLaw.path_coupling proves their sum is finite. BandLaw.copy_stream specializes the binning to a measurable truncated floor with resolution (j+2)⁻². It bounds the actual product-phase label error and the scale log error together.

6. SequenceLaw.output_coupling constructs the real experiment, including arbitrary prescribed draws at masked dates. It computes the label probabilities from interval lengths. The law of each information score is the image of an independent length-weighted label and full table of possible outputs. The proof lifts the summable errors to measurable events on this enlarged space.
7. SequenceLaw.lift_joint and pull_endpoint transport the independent-score approximation back to this experiment. RowModel.score_reduction applies RowModel.convergence from Filter-Energy-v6. All of these statements live together in the same Lean import environment.

8. Endpoint.lift_pair lifts an arbitrary coupling of two real sums to the original sequences. Endpoint.make_table draws the paired sequences independently over pieces, with a separate row for unused dates. Endpoint.assemble constructs a joint Gaussian approximation on a common space under the scalar estimates. The parity and clock maps are proved injective on their assigned indices.
9. RowModel.sum_reduction derives both bounded supports and invokes the score reduction using only the two estimates on scalar sums, the specified means and the other geometric and series hypotheses.

10. Transport.transport realizes the exact one-dimensional cost for all probabilities with first moments by common quantiles. Transport.dual_to_estimate constructs the needed coupling from bounds against Lipschitz functions vanishing at zero. These are reductions to a quantitative estimate, with no claim to novelty for the transport identity.

11. Heat.heat_cubic and Heat.matched check the Gaussian smoothing and cancellation argument. Heat.global_estimate sums the resulting harmonic cost. Heat.bounded_estimate supplies the coupling for a bounded real law, including the degenerate case. RowModel.physical_convergence applies this result to each actual marginal and discharges both remaining scalar hypotheses.

12. Rows.physical_crossings transfers the divergent crossing statement to the physical trajectory by disintegration. Rows.conditional_crossings transfers it to the conditional full-path laws for almost every report. Section 13 describes the resulting latent path statement. An observable test is constructed in Section 14.

13. Observer.observer_separation constructs a finite family of suffix tests for a fixed conditional law and proves singularity from crossings, positivity and the three endpoint estimates in Observer.Fits. The decoder uses a common rounded terminal coordinate and independent offsets. Section 14 states the exact additional hypotheses. The following steps verify them.

14. Observer.protect and Observer.all_intervals prove eventual separation from the cuts and simultaneous bounds on every interval ending at a late date. Observer.report_close uses the pointwise report diameters and monotonicity along the resets. Observer.stabilized proves exact row equality after rounding, and Observer.offset_bound proves inclusion of the earlier offsets in the finite grids.

15. Observer.physical_fit verifies the endpoint conditions for each compatible typical path. Observer.singular_fiber fixes one representative inside a report fiber. Rows.physical_divergence transfers all needed probability-one events to conditional laws and concludes singularity for all deletions simultaneously.

## Scope and indexing

The original reset schedule r supplies maskedMass, including all earlier long blocks and every eligible window. The model’s e.r = sparseResets r supplies the retained readouts. Pointwise invariance inside each retained readout fiber is a hypothesis on the measurable side variable. The log prior is independent of the multiplier sequence and supported in a bounded interval. The score laws use the weights of the half-open intervals. The scale parameter σ in Lean is the standard deviation τ of the log multiplier. The other variance v belongs to the channel score and may vanish.

Use positive observation dates and a fixed letter with a Dirac reference law at index zero and on erased dates for the paper’s experiment. Time zero has an unused independent scale. The general code also permits arbitrary prescribed laws on unused dates. All conditional conclusions are almost everywhere for a fixed mask. See Sections 11, 12 and 16 of the PDF for the exact hypothesis and the choice of encoding.

This closes both implications for the masked series with iid multipliers. It does not by itself check a simpler endpoint test, tail recovery, the opposite tail regime, a common exceptional set for every mask, or the hidden Markov extension. The elementary one-dimensional transport identity and Gaussian smoothing argument are used as proof tools without a priority claim.

## Reproduction

Use the pinned Lean 4.34.1 and Mathlib revision recorded in Filter-Energy-v6. Keep all three projects beside each other. Start in Filter-Energy-v6 in a fresh extraction with elan, Python and Git available.

    python join_proofs.py ../Lean-v8 ../Combined
    cd ../Combined
    lake update
    lake exe cache get
    cd ../Copy-Coupling-v9
    python check_coupling.py ../Combined ../Filter-Energy-v6
    python controls.py

The checker builds the imports, then compiles and kernel-replays the seven filter applications and the coupling module in dependency order with warnings as errors. The recorded run used matching local development imports and a pinned Mathlib checkout. All eight application files were compiled and kernel-replayed in a fresh temporary directory using the supplied checker. The 316 merged library sources were checked against matching local imports. Use the commands above to reproduce without a local development cache. In the final module 246 names are audited. Two are imported from BoundedTail and five are shared with the standalone bin application. The latter is a separate replay target. Never combine those five declarations twice in one environment.

The verification log, exact rational controls and checksum manifest are included. OpenAI tools assisted with programming, proof development, review and writing.
