# Information recovery with irregular precision in random lacunary codings

Robin Gounder and Samuel Schmidt · 18 December 2026 · Research draft

[Paper](Lean-v8/note/Information-Recovery.pdf) · [LaTeX](Lean-v8/note/Information-Recovery.tex) · [Classification note](Classification-v1/Endpoint-Classification.pdf) · [One-state criterion](Posterior-v4/One-State-Criterion.pdf)

This follow-up asks when an infinite suffix of a noisy record recovers a corrected point, given coarse and fine reports of the multipliers. Numbering here refers to the follow-up paper. The earlier paper in the parent directory has separate statements and verification records.

## What Lean checks

* [Independent multipliers](Classification-v1/README.md). The entry points in ClassificationApplication are positive_classification and masked_classification. These give the main classification and its deterministic mask version.
* [Hidden states and reports](Posterior-v4/README.md). Divergence of the cubic collision series in a single state suffices for a trivial conditional output tail. Square-summable log diameters give convergence with whole-report centering, conditional densities and the upper tail inclusion.
* [Variance and concentration](Posterior-v5/PosteriorVariance.lean). In Irregular.Posterior, positive_variance proves absolute covariance summability and positivity of the long-run variance for a stationary finite chain with strictly positive transitions. variance_expansion gives a constant correction to linear block variance with a geometrically decaying error. concentration gives a two-sided exponential bound for centered log sums with a fixed additive allowance, uniformly over initial distributions. The [replay log](Posterior-v5/variance-verification.txt) records 51 declarations including helpers compiled with warnings as errors and replayed against matching built imports.

## Open verification work

The full hidden Markov classification in Theorem 7 remains open in Lean. The conditional Gaussian approximation, transfer to the observation model, absolute continuity and singularity classification and reverse recovery inclusion require further work. Some explicit examples and sharpness results also remain outside the formal proof. Earlier scope notes describe their individual snapshots. This release makes no claim of independent peer review or priority. OpenAI tools assisted with the research, formalization, review and writing.

## Reproduction

Use Lean 4.34.1 via elan, Python 3.10 or later, Git and the pinned Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. From this directory run

    python Filter-Energy-v6/join_proofs.py Lean-v8 Combined
    cd Combined
    lake update
    lake exe cache get
    cd ..
    python Classification-v1/check_classification.py Combined Filter-Energy-v6
    python Posterior-v5/check_variance.py Combined Filter-Energy-v6

The final command rebuilds the posterior modules, checks their reported axioms and runs leanchecker. Add --fresh to replay the last module with transitive imports. The archived checks used matching local prebuilt imports. The file [START-HERE.md](START-HERE.md) describes the earlier components.
