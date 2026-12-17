# Which statement did Lean prove?

The source of record is [Lemma18.lean](lean/Lemma18.lean). The companion [note](note/Lemma-18-Moving-Boundary-Verification.pdf) uses the manuscript notation. In the formalization the distribution ν is a probability law on real sequences once it is identified with the pushforward of the coupled walk. The source of that law must be established separately.

## The endpoint quantifiers

For fixed w, fixed K and τ, and a fixed positive lower bound c, suppose that **for every sufficiently large real N and every pair** with c ≤ r₁, c ≤ r₂ − r₁ and r₂ ≤ 1, there exists a `WindowRealization` with the same underlying probability space, target walk law ν and rate constant C. The realization can vary with N and the endpoints. Uniformity is meaningful for 0 < c ≤ 1/2. The paper takes K > 0.

Then for every δ > 0 there is one threshold after which the following holds for every such pair and every deterministic e with |eⱼ| ≤ K/log log N. The survival probability divided by exp(−Q) differs from 1 by less than δ. The proof uses the real-power endpoints and the exact integral from the paper. Neither a limiting endpoint pair nor a single almost sure set working across uncountably many endpoints is required.

The stronger finite conclusion bounds the absolute relative error by

$$
8 C\frac{\log L}{\sqrt{L}},\qquad L=\log\log N,
$$

provided the specified bounds hold. No numerical value of C or effective threshold for the paper's model is certified. The separate theorem `conditional_moving_boundary` in [UniformWalk](lean/UniformWalk.lean) only needs vanishing errors and an eventual one-cycle bound. It does not impose this particular rate.

## Proof obligations

| Object | Required input | What Lean derives |
| --- | --- | --- |
| [CycleWindow](lean/CyclePaths.lean), [CycleCutoffs](lean/CycleCutoffs.lean) | Sufficient width and slack, bound on local variation, fixed mean spacing | Correct closed-endpoint count, deterministic coverage of the final partial cycle and the inner complete cycles, integer net including nonintegral endpoints |
| [WalkEmbedding](lean/WalkEmbedding.lean) | Same path B realizes W at random times and X at exponential times. Independent durations have mean one and uniformly bounded variance. Each time block has the stated oscillation and amplitude controls outside an exceptional event. | A stopped-sum maximal inequality, block normalization, geometric summation over all later blocks and a bound on the coupling cost |
| [CycleExperiment](lean/CycleProbability.lean), [Regeneration](lean/CycleInputs.lean) | Measurable independent maxima across cycles, actual path maxima almost surely, integrable initial delay, independent durations with specified mean and bounded variance, exact one-cycle tail | Clock concentration and two unconditional product bounds. No conditioning on the clock and no independence of a duration from its own maximum |
| [InitialExcursion](lean/WalkEmbedding.lean) | Level u below the adjusted barrier, Gaussian initial tail, pre-return exit inequality below u/2 | Exponentially small scale ratio and initial-leg error in [InitialLeg](lean/InitialLeg.lean) |
| [WindowSchedule](lean/WindowSchedule.lean) | Logarithmic coordinates in range, regularity on the extended window, exact cycle counts, level perturbation and derivative bounds | The derivative and local variation estimates, both hazard sums, and uniform one-cycle and quadratic bounds |
| [WalkRate](lean/RelativeRate.lean) | Scalar inequalities on the hazard, quadrature, relative error, one-cycle size and exceptional costs | Uniform factor 8 in the relative error, followed by the uniform small-error limit |
| [WindowRealization](lean/Lemma18.lean) | Correct interval in log time, law of the whole walk and all previous inputs on one extension, for each allowed window | The original event, its measurability, transfer of its probability to ν and the uniform conclusion |

## First missing construction

In the paper the multipliers are iid, supported on a positive compact interval with bounded density. The target sequence is Vⱼ = ∑ᵢ₌₁ʲ (log Aᵢ − χ). Its law cannot simply be assigned to a process that happens to have the same variance. The next construction must represent that law on a common extension. The proof in the paper suggests these intermediate goals.

1. For the negative and positive magnitude measures of a standardized increment, normalize the pair density (l+u)/m. Prove the exit distribution, finite second moment of the duration and mean one. Iterate with independent pairs and Brownian increments, obtaining equality of the whole sequence law.
2. Prove simultaneous Brownian oscillation on each block and the amplitude estimate. The integer samples alone cannot control spikes between samples. These estimates supply `WalkEmbedding.osc`, `amplitude` and `exception`. The current Boolean condition on a path outside the exceptional set is not a Lean assertion that B is Brownian.
3. For the exponential-time normalized process, derive the stationary initial tail, stopping laws at 0 and 1, independence across cycles, and the required moments. [ScalePassage](lean/ScalePassage.lean) verifies the generator equations and candidate cycle-mean integral identity separately. It does not justify substituting a random stopping time into a martingale.
4. Instantiate the parameters for the real schedule and discharge the estimates uniformly. Global continuity is convenient in the Lean code. Constant extension to the left of the eventual smooth region leaves the late integrals unchanged. The application uses control through b+5d for quadrature. A check only on [a,b] would be insufficient.
5. Apply the result to the actual missed-excursion and recovery events of Theorem 16. The channel estimates and the conditioning on bin labels in that theorem remain additional obligations.

## Interpretation for the paper

A defensible statement is “A Lean supplement verifies a conditional quantitative reduction of Lemma 18, including the clock, scale, quadrature and relative-error arguments.” Claiming that the original lemma or the full precision theorem has been verified would overstate the result. The [trace](DEPENDENCIES.md) distinguishes separately checked calculations from those which actually occur in the final proof.
