# Endpoint tests and conditional classification for irregular precision

Robin Gounder and Samuel Schmidt · 18 December 2026 · Version 1

Start with Endpoint-Classification.pdf. This supplement and the four adjoining libraries give one Lean proof of each of the following results for iid multipliers. Earlier scope statements in the individual libraries describe what those libraries alone established.

* Irregular.FullClock.positive_classification gives the three conclusions in Theorem 1 of Information recovery with irregular precision in random lacunary codings. Use positive dates, a constant report at zero and a point-mass output reference at zero. The endpoint test is Irregular.FullClock.passes.
* Irregular.FullClock.masked_classification gives the same conclusions for each fixed deterministic observation set using the masked Gaussian window series. This covers the iid classification in Theorem 8. A missing output uses a point mass. Irregular.zero_density_mass gives the zero-density consequence and Irregular.masked_mass_stability gives the universal stability implication at the Gaussian level.
* Irregular.FullClock.full_classification permits a genuine extra date-zero channel observation. For the paper, use positive_classification.

## Proof map

Read classified and identifies first. Each theorem constructs one disintegration of the actual joint law. For almost every report, classified gives absolute continuity, completed-tail triviality and convergence in suffix total variation on the convergent branch. On divergence it gives singularity after every finite deletion, and for summable squared reset widths it gives a conditionally absolutely continuous positive limit and both event inclusions for its generated field. For nonsummable squared widths the tail is trivial in either regime. The probability-one statement is for a fixed deterministic mask.

In the physical declarations m₀ denotes channel information I, σ denotes the multiplier log deviation τ, and v is the information variance. The critical variance is (v+τ²)m. The initial distribution is for log x and can be atomic. The code uses numbered reset blocks from zero but physical reset times start at one. A reset precision function on all natural numbers can be obtained by extending it by zero off resets. The code requires a finite image bound for each reset map on all real inputs, so assign off-support inputs to an existing bin. Bin maps at other times have countable range. Standard Borel structures on finite alphabets are the usual discrete ones. The report law is the pushforward by packet. No assumption of independence between different blocks' endpoint scores is made.

The comparison of sums is an equivalence of convergence. In the positive drift regime, full_of_end controls repeated tests in a block using the almost-sure margin theorem. end_of_full accounts for clipping via a summable union bound. At criticality risk_sum bounds ambiguous comparisons around a deterministic deficit. motion_cross uses a first crossing and a centered Gaussian increment. The covariance of scale endpoints uses one common walk. The formulas include v=0 and finite long-block lists.

## Reproduction

Use elan with Lean 4.34.1, Git, Python 3 and the pinned Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. Start in the root of a fresh extraction.

    python Filter-Energy-v6/join_proofs.py Lean-v8 Combined
    cd Combined
    lake update
    lake exe cache get
    cd ..
    python Classification-v1/check_classification.py Combined Filter-Energy-v6

For a separate rebuild of the entire combined library including the supporting examples, run python Combined/replay.py --fresh after preparing Combined. The check_classification script recompiles the ten application modules into a temporary directory, checks the declared axiom lists, and replays each module. The recorded development run used the optional matching local imports and pinned Mathlib checkout. Its 316 imported library sources were compared to the combined source tree. The final module adds 51 checked theorem declarations, including helper results. verification.txt records its own build and kernel replay. application-replay.txt records all ten modules. The separate fresh kernel run is described in fresh-replay.txt. To include that final transitive import check in a new build, use check_fresh.py in place of check_classification.py.

## Limits

These files do not establish priority, computer verification of the prose, or external peer review. The hidden Markov extension, explicit spacing and covariance calculations, and full physical realizations of the sharpness examples remain separate questions. Earlier assumptions in the coupling and recovery supplements are discharged here for this model. The cubic sufficient condition in the recovery supplement does not assert a converse. OpenAI tools assisted with mathematics, formalization, writing and review.
