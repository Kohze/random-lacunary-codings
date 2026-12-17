# What the negative tests establish

[review.py](review.py) first checks the original source hashes and rebuilds all 23 Lean files. It changes one statement in a temporary copy per test, retains the original proof and removes subsequent declarations. It requires a diagnostic within the original proof. A failed proof by itself would not show the altered statement to be false. [BoundaryControls.lean](BoundaryControls.lean) supplies six separately checked mathematical controls.

| Modified theorem | False modification | Witness in BoundaryControls |
| --- | --- | --- |
| `ouScale_bound` | Drop the leading factor u from the normalized scale | `missing_factor` uses u = 4. The actual bound implies H(4) exp(−8) ≤ 5/16. |
| `cycle_count_iff` | Allow the index to equal the number of grid sites | `extra_site` uses start 1, step 1 and endpoint 4. The extra site is 5. |
| `halfway_scale` | Strengthen the decay to 8 exp(−u²) | `fast_decay` contradicts it at u = 4 using separate reciprocal and direct scale bounds. |
| `avoidance_relative_error` | Change the upper correction from ε exp(Q) to ε | `unscaled_exception` checks the single-cycle numerical instance below. |
| `cycle_clock_bound` | Drop the delay contribution | `delay_counterexample` gives probability 1 at index 0 with constant delay 2 and d = 1. The variance term is zero. One may take all durations identically one. |
| `outer_implies_walk` | Replace control of the initial path by True | `initial_counterexample` satisfies the other hypotheses and fails at sample 1. |

For the unscaled exception take both index sets to be singletons. Set p = q = Q = ε = 1/2, E = 0 and P = 1. The product is 1/2 and the error on its sum is zero. Both original product hypotheses hold. The altered conclusion would give exp(1/2) ≤ 1 + 1/2. Lean proves the opposite strict inequality. For the delay and unscaled exception the counterexample declarations check the decisive numerical inequalities. The identifications with the respective hypotheses are given here.

The deterministic initial example has window [0,6], mean spacing and clock tolerance both 1, cycle starts 2+i and zero barrier. The continuous-time index is real but path continuity is not assumed in the deterministic implication. The function is 0 before 2 and −1 afterwards. Every cycle maximum is −1. The normalized sequence starts with 1 at j = 1 and equals 0 otherwise. Its allowed discrepancy is 1. The example isolates the need for the initial leg and makes no claim to be an OU sample path.

[CutoffControl.lean](CutoffControl.lean) tests a grid point exactly on the threshold, exclusion of the next site, the one-site count and constant-schedule quadrature for the outer cutoff. [QuadratureControl.lean](QuadratureControl.lean) checks the general grid formula at w = 1. The constant schedule is a control for quadrature alone.

The [trace program](Trace.lean) follows local constants used in proof bodies starting at `Lacunary.lemma18_conditional`. It does not infer a quantitative measure of proof completeness. The [transcript](review-log.txt) records both the outcome of the controls and the reachability count.
