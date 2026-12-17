# The precision integral test in Lean

**Research supplement 1 · 16 December 2026**  
Robin Gounder and Samuel Schmidt, *A Tail Dichotomy for Random Lacunary Codings*, revision 5, Theorem 16, page 23.

**Partial formalization.** Lean proves two conditional implications. The hypotheses include estimates for the random walk, the channel and the competing candidates. Deriving these estimates for the experiment in the paper remains open in this formalization. Neither implication alone verifies Theorem 16 from its stated hypotheses.

| Start here | Content |
| --- | --- |
| [Scope and proof obligations](FORMALIZATION.md) | Correspondence with the manuscript and limits of the certificate |
| [Rounded horizons](GRID.md) | Hand proof matching the actual sample locations to the grid assumptions |
| [Convergence](lean/IntegralConvergence.lean) | Absolute continuity, triviality of the tail and convergence in total variation |
| [Divergence](lean/IntegralDivergence.lean) | Singularity, recovery by a measurable decoder and the converse tail inclusion |
| [Dependency table](DEPENDENCIES.md) | Public theorems reached through the proof terms of each implication |
| [Review controls](CONTROLS.md) | Five false variants, with counterexamples |
| [Two explicit examples](EXAMPLES.md) | Compatibility of the inputs on simpler models, checked in prose |
| [Kernel transcript](lean/verification.txt) and [control transcript](review-log.txt) | Source hashes, axiom reports, replay and checks |
| Manuscript source at the repository root | Public preprint based on revision 5, especially §9 |

## Reproduce the checks

Use Git, Python 3.10 or later, and Lean via elan. The pinned versions are Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the extracted directory run

```text
python -B check_package.py
cd lean
lake update
lake exe cache get
lake build Mathlib.MeasureTheory.Measure.MeasuredSets
python -B replay.py --fresh --jobs 4
cd ..
python -B review.py --jobs 4
```

The first command checks the files against their recorded checksums and cross-checks both transcripts against the sources and dependency table. It needs only Python. These checks detect inconsistencies and accidental changes. They cannot authenticate the archive.

With a prebuilt Mathlib checkout at that revision, the two Python commands can instead take `--mathlib ABSOLUTE_PATH_TO_CHECKOUT` and skip the Lake setup. This was the configuration used for the supplied transcripts. The checkout needs the imported Mathlib modules compiled. Reduce the job count if memory is limited.

`replay.py` recompiles the local modules in a temporary directory, treats warnings as errors, checks the public theorem inventory against `Audit.lean`, and checks the axioms reported by Lean. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. With `--fresh`, Lean's kernel checker also replays the imported declarations. This uses compiled dependencies. It does not rebuild Mathlib from source or supply a second independent proof kernel.

`review.py` verifies the Lean source hashes against the transcript and recompiles the originals before running [Trace.lean](Trace.lean) and the negative tests in temporary files. File checksums in `SHA256SUMS` cover the distributed files except the checksum list itself. Verify them before running Lake, which creates local build files.

This supplement was developed with AI assistance, including proof construction, internal adversarial review and test design. The preprint has not been externally peer reviewed.
