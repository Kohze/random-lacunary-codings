# Lemma 18 in Lean

**Conditional verification, version 1 · 16 December 2026**

Companion to Robin Gounder and Samuel Schmidt, *A tail dichotomy for random lacunary codings*, revision 5, Section 9.1. The project is self-contained apart from Lean and its pinned dependencies.

**The original lemma is still open in this formalization.** Lean derives the moving-boundary conclusion from a probabilistic construction with explicit quantitative estimates. The construction has to work for the particular walk in the paper. Neither its existence nor those estimates for that walk have been proved in Lean. In particular, a theorem about a walk with an arbitrary bounded increment density does not follow from the checked declarations alone.

## Read the result

- [Four-page note](note/Lemma-18-Moving-Boundary-Verification.pdf) and [LaTeX source](note/Lemma-18-Moving-Boundary-Verification.tex). Page 4 gives a hand calculation of the asymptotic budgets.
- [Final Lean statement](lean/Lemma18.lean). Start with `WindowRealization`, then read `walk_window_estimate` and `lemma18_conditional`.
- [Formal coverage](SCOPE.md) and [dependency table](DEPENDENCIES.md). The table distinguishes results used by the final proof from separately checked support.
- [Adversarial controls](CONTROLS.md), [main verification transcript](lean/verification.txt) and [control transcript](review-log.txt).
- Manuscript source at the repository root, label `lem:ougap`.

There are 22 proof modules, one audit module and 63 public theorem declarations. Two theorems in the unchanged `CycleError.lean` are carried over from the previous package. The 61 additions and the six separate counterexamples are internal proof results. They are not independent claims of research novelty.

## Reproduce

From the extracted folder, use Python 3.10 or later, Git, and Lean via elan. The toolchain is Lean 4.34.1. Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```text
python -B check_package.py
cd lean
lake update
lake exe cache get
python -B replay.py --fresh --jobs 4
cd ..
python -B review.py --jobs 4
```

The first command requires only Python. It checks distributed file hashes, the theorem lists and source links. Run it before modifying sources. If a compiled Mathlib module is unavailable from the cache, use `lake build Audit` in the lean directory to build missing dependencies. Lower the Python job count on memory-constrained machines.

Alternatively pass `--mathlib ABSOLUTE_PATH_TO_CHECKOUT` to both replay.py and review.py using a prebuilt Mathlib checkout at the pinned revision. This was the configuration used to create the supplied logs. Both scripts rebuild the project sources in temporary directories. The scripts reject unexpected compiler or Mathlib versions and treat project warnings as errors.

The main audit checks all 63 public theorem names and their reported axioms. The allowed set consists of `propext`, `Classical.choice` and `Quot.sound`. With `--fresh`, Lean's kernel checker also replays the imported declarations. It uses compiled dependencies. The review script has its own kernel replay for the three control modules. The SHA-256 checksums detect accidental changes and do not authenticate authorship or establish priority.

AI assisted with formalization, review, testing and writing. The files document an internal verification exercise. They do not constitute peer review.
