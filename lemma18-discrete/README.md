# A discrete proof of the moving-boundary estimate

Robin Gounder and Samuel Schmidt · 18 December 2026

This supplement proves Lemma 18 in Section 9.1 of [A tail dichotomy for random lacunary codings, v1.0.0](https://github.com/Kohze/random-lacunary-codings/releases/tag/v1.0.0). It is a separate Lean project. The published release contains the earlier conditional argument. This package supplies a direct proof and leaves the released files unchanged.

## Read the proof

- [Four-page mathematical note](note/Lemma-18-Discrete-Proof.pdf) and [LaTeX source](note/Lemma-18-Discrete-Proof.tex).
- [Expanded statement](checks/CheckStatement.lean). The final example spells out the whole event, constant and integral using only standard definitions. Its proof is one application of the multiplier theorem.
- [Multiplier theorem](lean/LogProducts.lean), `Lacunary.lemma18_scales`. This is the main entry point for the paper.
- [Standardized walk](lean/DiscreteLemma18.lean), `Lacunary.lemma18` and `Lacunary.lemma18_direct`.
- [Verification transcript](lean/verification.txt) and [local theorem trace](checks/trace.txt).

## What is proved

For every tolerance δ > 0 there is a threshold for N, independent of the endpoints and perturbations, above which the absolute value of the survival probability divided by exp(−Q) minus one is less than δ. The event includes both integer endpoints. This is relative accuracy even where the probability tends to zero.

The scales are independent measurable variables supported almost surely in a common compact positive interval with common log mean χ and variance τ², τ > 0. A common bounded density is unnecessary. Index zero in Lean corresponds to the first multiplier in the paper. The proof converts the log product to a standardized sum almost surely as an equality of laws on the whole path space.

The main specialization assumes the paper's bounds on w and its derivative eventually and fixed positive lower bounds on r₁ and r₂ − r₁. The stronger walk theorem permits log N times (r₂ − r₁) ≥ 1, K ≥ 0, and the weaker eventual lower bound w ≥ 1. The schedule is fixed. The threshold may depend on the walk, schedule, lower endpoint bound, perturbation constant, and δ.

## How the proof fits together

1. `PotentialCore`, `ShiftKernel`, `PotentialMono` and `OUPotential` give the potential, its derivatives and the large positive height estimate. `LocalGenerator` and `ExpectedGenerator` derive its discrete drift.
2. `WalkState`, `ModerateTail`, `WalkAssumptions` and `WalkDrift` derive independence of the next step, tails, surviving moments and integrated drift from the walk hypotheses.
3. `ExitFlux`, `StoppedProduct`, `DiscreteBudget` and `KilledWalk` give two finite product inequalities. The sign of the exit term is controlled on every actual first crossing. The two sides use slightly different coefficients.
4. `ScheduleBounds`, `SmallJump`, `ExitCalibration` and `CalibratedWindow` control the potential at a crossing. `TickQuadrature` and `TickLocal` account for rounding and integration. `WindowSqueeze`, `WindowUniform` and `LossLimits` show the errors vanish after multiplication by exp(Q).
5. `WalkEvent` gives the exact closed window. `DiscreteLemma18` takes the uniform limit. `LogProducts` proves the reduction for the paper's multipliers.

No Brownian embedding, regenerative construction, or assumed survival estimate is an input. This verifies the conclusion of Lemma 18 by a different proof. It does not formalize the Brownian construction in the manuscript, certify the rest of the paper, or establish priority for this proof. The final asymptotic theorem does not assert a separate explicit error rate.

## Reproduce

Use Python 3.10 or later, Git, and Lean via elan. From the extracted directory run

```text
python check_package.py
cd lean
lake update
lake exe cache get
python replay.py --jobs 4
```

With an existing built checkout of the pinned mathlib revision, the last three commands can instead be replaced by `python replay.py --mathlib PATH_TO_MATHLIB --jobs 4`. Use the mathlib checkout itself as the path. The project pins Lean 4.34.1 and mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.

The included replay rebuilds all 35 proof modules and Audit in a temporary directory with warnings treated as errors, checks the axiom dependencies of all 110 named public theorems and lemmas, and runs leanchecker on the local modules. The allowed axioms are propext, Classical.choice and Quot.sound. The included run uses the pinned prebuilt libraries. Add `--fresh` to replay transitive library imports too.

For the additional expanded statement check, after setting up Lake dependencies run from the lean directory

```text
lake build LogProducts
lake env lean -DwarningAsError=true ../checks/CheckStatement.lean
lake env lean -DwarningAsError=true ../checks/StatementControls.lean
```

The second file checks four deliberate changes to the expanded statement. Lean rejects an open lower endpoint, a sign reversal for the fixed perturbation, a modified boundary constant, and a changed log denominator as definitional replacements. The unchanged statement must then succeed. These are checks of exact correspondence. A modified theorem may still be mathematically true.

The trace follows local proof bodies from the multiplier theorem. Each EDGE line records a reachable theorem, including private and automatically generated declarations. It need not be a direct call. The trace is a navigation aid. Of the 110 audited public results, 98 appear in this traversal. The additional checks are separate from the audited modules.

The checksum script checks local file integrity and log consistency only. It does not run Lean or attest authorship. The two Lean projects share declaration names, so build this directory separately from the older conditional supplement.

AI assisted with proof development, review, and drafting.
