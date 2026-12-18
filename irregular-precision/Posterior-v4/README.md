# A one-state criterion for conditional tail triviality

Research supplement, 18 December 2026. Robin Gounder and Samuel Schmidt. Start with One-State-Criterion.pdf, then markov_one_state in PosteriorSeries.lean and markov_square in PosteriorCenter.lean. All results are in the namespace Irregular.Posterior.

## What was checked

Let p(j,s,u) be the probability of label u at date j under the emission law of state s. Put H(j,s) equal to the sum over labels of p(j,s,u) cubed. The chain is finite, has an arbitrary initial law, and every entry of its fixed transition matrix is at least a common c > 0. The reports are coordinatewise countable Borel functions of the emitted multipliers. Emission laws have bounded densities on a common compact positive interval. The initial log position has an arbitrary independent probability law. The mask is fixed and deterministic.

* screen_transition derives the full future screening identity from the one-step event form of the Markov property. No assumption is made that hidden states remain observable or can be inferred.
* cubic_iff proves that the sampled costs H(j,T_j) are summable almost surely exactly when the costs in each individual state are summable. The stopped-sum estimate hits_diverge works with any deterministic weights between zero and one.
* markov_one_state proves conditional output tail triviality if the series in at least one state diverges. The conditional law given the entire report is explicit in givenReports. The full-measure set of reports is common to all completed tail events for a fixed experiment.
* markov_reset_series gives the manuscript's nonsummable reset-width implication using a count bound at reset times. It needs no diameter estimate between resets.
* markov_centered_limit proves conditional density of the limiting log position and the upper inclusion for the completed output tail, for every measurable centered limit that exists on that fiber.

* markov_square supplies this convergence for square-summable bounds on the within-bin log diameters. wholeMean is the exact finite sum of conditional log means under the conditional physical kernel. Both the corrected log position and its exponential have conditional densities. markov_summable_resets specializes this to the manuscript's envelope of reset and fine widths.
* selector_m, select_limit and joint_limit use a single jointly measurable limsup of the corrected positions. For joint_limit apply given_joint, measurability of the packet and markov_square. Null reports have no assigned interpretation beyond the convention built into the conditional kernel.

## How centering works

The provisional center uses the reference law's bin mean, then an offset from a time-dependent equation on the finite state space. Neither has to equal the posterior mean. Positivity contracts state oscillations, and a geometric convolution preserves square summability. A bounded correction reduces the errors to martingale differences. The proof derives an integrable maximum by controlling the running positive maxima of the martingale and its negative in L². Project this bound to the scale path and disintegrate. Dominated convergence now works for the conditional expectations on almost every report. Subtracting them cancels the provisional offsets.

## Reading the model

Use the law of the canonical state path for θ, the state laws for M, and a uniform reference probability m dominating them on the band. Countable reports may be encoded in the natural numbers. The type Binning includes a reference measure as a parameter. Repacking keeps the actual label function unchanged. Use a constant report and an unobserved letter at date zero. Start the chain one date earlier for the stationary model. Assign a fixed existing output letter at each erased date. This is equivalent to adjoining a dummy in those deterministic slots. The symbol μ in these statements is the law of log x. The real-valued limit corresponds to log Z in the paper.

The paper example with two equivalent emission densities and the alternative mixture proof explain the result. They are prose. The checked argument uses an additive-event average, invariant under changing a finite prefix with a compensating shift, to identify a common conditional zero–one value.

## Boundary of the result

These implications give no converse from finite cubic costs to a nontrivial output tail. The series test in this supplement is distinct from the Gaussian series used to classify absolute continuity and singularity. The dependent Gaussian approximation and observation estimates, classification into absolute continuity and singularity, and the lower recovery inclusion remain outside the hidden Markov supplement. The example and alternative proof on pages 2 and 3 are illustrative. This version makes no claim of priority or independent human review. OpenAI tools assisted with the mathematics, Lean formalization, review and writing.

## Reproduction

The combined archive includes the iid classification snapshot for its dependencies. The four additional modules depend on RecoveryApplication and the tail library. The iid endpoint module is separate. Use Python 3, Git, elan with Lean 4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. From the extracted archive run

    python Filter-Energy-v6/join_proofs.py Lean-v8 Combined
    cd Combined
    lake update
    lake exe cache get
    cd ..
    python Posterior-v4/check_posterior.py Combined Filter-Energy-v6

Pass --fresh to the last command to replay the final theorem module with its transitive imports. The script checks the declared axiom lists and runs leanchecker. The development build used matching local compiled imports for the supporting library. The first twelve application modules were compiled and replayed together. PosteriorCenter was compiled against those matching imports and replayed separately. The four module logs identify 23, 55, 12 and 64 theorem declarations including helpers. PosteriorOutput was also checked with --fresh. The final two modules had separate regular kernel replays. Only propext, Classical.choice and Quot.sound were allowed. The text files and the PDF are outside the scope of the Lean kernel.

To typeset the supplement, run XeLaTeX twice on One-State-Criterion.tex with Times New Roman and newtxmath installed.
