# A tail dichotomy for random lacunary codings

**Robin Gounder and Samuel Schmidt · 17 December 2026 · Preprint v1.0.0**

[Read the paper](A-Tail-Dichotomy-for-Random-Lacunary-Codings.pdf) · [LaTeX](A-Tail-Dichotomy-for-Random-Lacunary-Codings.tex) · [Discrete proof of Lemma 18](lemma18-discrete/note/Lemma-18-Discrete-Proof.pdf) · [Original release](https://github.com/Kohze/random-lacunary-codings/releases/tag/v1.0.0)

How much can a sequence of coarse observations reveal about the point that generated it, even after discarding any finite prefix? We study this question for products of random scales. With known scales the answer depends on entropy, mean logarithmic growth and source dimension. Under noise and rounding, the tail can recover a corrected point even when uncertainty about the original point persists.

**Verification update · 18 December 2026 · [v1.1.0](https://github.com/Kohze/random-lacunary-codings/releases/tag/v1.1.0)**

Lean now proves Lemma 18 from the multiplier assumptions in the paper. The [four-page note](lemma18-discrete/note/Lemma-18-Discrete-Proof.pdf) gives a direct discrete argument. The [expanded statement](lemma18-discrete/checks/CheckStatement.lean) spells out the event and normalization. The original preprint and earlier conditional verification remain unchanged.

The preprint awaits external peer review. The other numbered results retain their previous verification status, including the conditional proof of Theorem 16.

## Follow-up paper · v1.2.0

[Information recovery with irregular precision in random lacunary codings](irregular-precision/Lean-v8/note/Information-Recovery.pdf) · [Proof map and reproduction](irregular-precision/README.md)

This separate research draft includes a Lean proof of the classification for independent multipliers with deterministic masks. The hidden Markov extension has partial verification, including the one-state criterion, centering, long-run variance and concentration.

## Where to start

| Material | Scope |
| --- | --- |
| [Coverage of the 26 statements](COVERAGE.md) and [internal review](AUDIT.md) | Original 17 checks and corrections leading to revision 5 |
| [Theorem 16](theorem16/README.md) and [remaining obligations](theorem16/FORMALIZATION.md) | Both branches of the precision integral test, conditional on explicit estimates |
| [Lemma 18, discrete proof](lemma18-discrete/README.md) and [Lean theorem](lemma18-discrete/lean/LogProducts.lean) | Uniform relative error for the original moving boundary, including the reduction from products of random scales. |
| [Lemma 18, original approach](lemma18/README.md) | Historical conditional verification from v1.0.0. The direct proof avoids the Brownian construction. |
| [Alternative derivation](REPROOF.md) and [rotation test](ROTATION.md) | Additional mathematical arguments in prose |

The public manuscript retains the mathematical text of revision 5. The title page and verification section identify this release and describe the proof supplements.

## Critical precision

Suppose the information per noisy observation equals the mean logarithmic growth of the scales. How accurately must each multiplier be reported to retain information in the infinite tail? In Theorem 16 the threshold depends on the moving average of the boundary parameter $w$ over an interval of length $\log 2$ in $L=\log\log N$. For equal bins in the stated class, divergence of

$$
\int^\infty (\log L)\exp\left(-\frac{1}{\log 2}\int_{L-\log 2}^{L}w(v)\,dv\right)\,dL
$$

gives recovery of the corrected point $Z$. Convergence gives a trivial tail. The original source point has a posterior of dimension $d$ even given the full rounded record. In particular these conclusions concern different random variables.

Corollary 17 gives a test case. Take $w(L)=(1+\delta\sin(2\pi L/\log 2))\log L+\beta\log\log L$ with $|\delta|<1$. For $\delta\ne0$ and $\beta>2$ the pointwise substitute predicts recovery. The moving average gives a trivial tail.

## Phase classification in Section 10

For the schedule (29) with an irrational ratio of frequencies, Theorem 22 reduces the recovery question to the series (31) under the integral test of Theorem 16. In the range $1<\beta\le3/2$, the recovery phases are either absent or dense with Hausdorff dimension $3-2\beta$ and Lebesgue measure zero. For example, take $\beta=5/4$ and choose the partial quotients so that $\log\log q_{i+1}\ge q_i$ eventually. The phase zero permits recovery. Almost every other phase gives a trivial tail. The exceptional set has dimension $1/2$ in every open arc.

Theorem 25 gives the spectrum of the phase exponent. Proposition 26 exhibits different critical Hausdorff measures at identical dimension. Corollary 21 relaxes the differentiability condition for the precision schedule. The statement only requires a bound on total variation together with the original upper and lower growth bounds.

## Initial Lean checks

Lean checks 17 declarations from selected parts of the argument. Each file uses the namespace Lacunary.

| Source | Result | What is assumed or omitted |
| --- | --- | --- |
| [OverlappingWindows](lean/OverlappingWindows.lean) | The union of finitely many events has measure at least $(1-r)\sum b_j/(2A)$. | The event measures are at least $b_j$ and for $j\le k$ intersections have measure at most $A b_j r^{k-j}$, with $0\le r<1$ and $A>0$. |
| [Epochs](lean/Epochs.lean) | Almost surely infinitely many epochs contain a success. | The preceding estimates hold uniformly, epoch failures are independent and every tail has arbitrarily large finite sums of weights. In the paper these hypotheses are applied after restriction to one residue class. |
| [PrecisionTest](lean/PrecisionTest.lean) | The integral with averaged boundary $B(L)=\log L+\beta\log\log L+O(1)$ converges exactly for $\beta>2$. | A measurable boundary and a uniform additive bound on the tested ray are assumed. |
| [Oscillation](lean/Oscillation.lean) | Continuity, a bounded error estimate and the full analytic integral criterion for the oscillatory example. | Clipping the input below 2 makes the function globally continuous. The tested ray begins at $\exp(4)$, so clipping never affects its averaging windows. |
| [Harmonics](lean/Harmonics.lean) | A single harmonic integrates exactly. Two harmonics give the required average. Freezing the logarithmic amplitudes gives bounded error for a bounded continuous coefficient. | Angular frequencies use radians. The harmonics require a nonzero frequency and nonzero gain. The two-frequency schedule has both properties. |
| [GridBound](lean/GridBound.lean) | Two-sided Gaussian grid estimates, including perturbations of each distance. | The nearest offset is already centered. After rescaling, the perturbed upper bound has the exponent in Lemma 23. |
| [Support](lean/Support.lean) | The support-restricted grid bound, the affinity identity and the expected contraction after enlargement. | Assumes posterior support and grid margins, nonnegative rows, and bounds on the mismatch probability, conditional integrand and cut cost. |
| [CycleError](lean/CycleError.lean) | Bounds for products of survival factors and for the normalized survival probability. | Requires the deterministic sandwich and bounds on the probability sums. The construction of the stochastic sandwich and its asymptotic inputs are outside Lean. |
| [RotationCutoff](lean/RotationCutoff.lean) | Two-sided estimate for an exponential cutoff of a nonnegative decreasing weight sequence. | Supply $w(j)=(j+1)^{\delta-1}$, the integer cutoff, $t=a'd_i^2$ and the elementary inequalities for $tm$. The logarithmic and power estimates for the partial sum of the weights use integral comparison in the paper. |

For the epoch comparison take $b_l=c_7 b_l^*$, $r=\exp(-c_9)$ and $A=C_7/c_7$ in the notation of Section 9.3. The lower bound uses the joint scale and information event. The upper bound drops the information event before applying the overlap estimate.

**Outside this initial package** are the stochastic moving-barrier estimate, the verification of the epoch hypotheses for the copied walks, the passage from grid sums to the integral, the coding arguments, the continued fraction and Hausdorff measure proofs and the full theorem statements. The manuscript supplies mathematical proofs for review. The kernel checks do not establish priority or external peer review.

## Review and controls

The [audit report](AUDIT.md) describes the changes from revision 4 and the limits of these checks. The [independent derivation](REPROOF.md) uses negative excursions and a strong approximation to test the moving-boundary constant. The [proof map](COVERAGE.md) lists the evidence for each numbered result. Run `python -B audit_controls.py` from the package root to repeat the finite controls with standard Python. Compare the output with [checks.txt](checks.txt).

## Reproduce the checks

Run `python -B verify.py` from the root with Python 3.10 or later. This checks the release hashes and links, compares the Lean sources with the recorded axiom and kernel transcripts, and reruns the finite controls. GitHub Actions runs this same check. These steps do not recompile Lean.

The four Lean projects are separate. The original three share declarations and contain 141 distinct public theorem names. The additional discrete proof project audits 110 public declarations, including results shared with earlier projects. Run its [replay and statement checks](lemma18-discrete/README.md#reproduce) separately. The included transcript replays all local modules using the pinned prebuilt libraries.

For fresh Lean checks, work in an extracted copy. Follow the instructions below for the initial project, then follow the [Theorem 16 replay](theorem16/README.md) and [original Lemma 18 replay](lemma18/README.md) in their respective directories. Each project pins Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The logs distributed with the paper come from the original verification runs. The Lean proof files are byte-identical to those checked versions.

### Initial project

The [log](lean/verification.txt) records isolated compilation, source hashes, 17 axiom checks and fresh kernel replay of the audit module with its transitive imports. Use Lean 4.34.1, Elan, Python 3.10 or later and Git. Mathlib is pinned in the Lake file. To replay from this directory, run the following commands in a working copy.

~~~text
cd lean
lake update
lake exe cache get
python -B replay.py --fresh --jobs 2
cd ..
python -B mutations.py
~~~

With an existing checkout, pass the path to the prebuilt pinned Mathlib repository using the --mathlib option. This option works for both scripts. The --fresh flag includes transitive imports in the kernel replay. The recorded replay used four compilation jobs. The [mutation run](mutation-checks.txt) recompiled three unchanged modules and then tested five intentionally false variants in a temporary directory.

To rebuild the manuscript or the [original technical note](lemma18/note/Lemma-18-Moving-Boundary-Verification.tex), run XeLaTeX three times on the supplied source with Times New Roman and newtxmath installed. For a byte-level comparison before rebuilding, use SHA256SUMS at the package root.

OpenAI models assisted with mathematical development, formalization, review and drafting.
