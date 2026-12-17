# Which parts of Theorem 16 have been verified?

The manuscript at the repository root uses the label `th:ouprecision`. At critical mutual information $I=\chi$, it specifies a precision schedule $w$, a growth scale $M_w$, and conditions on the observed partitions. The Lean results begin later in the argument. They quantify over measures, events, kernels and numerical estimates. In particular neither theorem takes $I=\chi$ or the count and mesh bounds as sufficient inputs.

The two exact statements are [integral_convergence_branch](lean/IntegralConvergence.lean) and [integral_divergence_branch](lean/IntegralDivergence.lean), in namespace `Lacunary`. The words “input” and “proved” below refer to these two statements. A separate supporting lemma may help verify an input without being used by either statement.

## 1. Common integral and grid

For $L=\log\log N$ the definitions give

$$
B(L)=\frac{1}{\log 2}\int_{L-\log 2}^L w(v)\,dv,\qquad
r_B(L)=\log L\,e^{-B(L)}.
$$

The Lean test is `IntegrableOn (rate (logWindow w)) (Ioi a)`. Here $a>1$, so the rate is positive. Global continuity of $w$ is a convenient hypothesis. A schedule defined only on a late half-line can be extended constantly to its left and the cutoff chosen at least $\log 2$ beyond the join. The paper's moving barrier uses a different auxiliary function also denoted by $B$. The Lean grid uses the **average**.

* **Input.** [PrecisionGrid](lean/PrecisionWindows.lean) partitions consecutive epochs of a fixed positive width into variable numbers of cells. Each cell has width comparable to $1/\log L$ and bounded oscillation of $B$ relative to its sample point. Event estimates are required on all these cells, so the grid should start sufficiently late.
* **Proved.** [epoch_grid_iff](lean/IntegralEpochs.lean) shows that the integral is finite exactly when the sums of $e^{-B}$ over the samples are summable across epochs. The endpoint derivative of the moving mean is proved in [GridOscillation](lean/GridOscillation.lean). A supporting result bounds oscillation from logarithmic growth and the displacement of the sample.
* **Outstanding.** Construct both actual arrays of rounded horizons and check the integer endpoints, shifted window lengths, sample errors and disjointness of the chosen increment blocks. Verify the count and mesh hypotheses for the equal-bin corollary.

## 2. Finite integral, §9.2

**Input from excursions.** For a missed-excursion event $F_{ij}$ with hazard $Q_{ij}$ the two bounds are $\mu(F_{ij})e^{Q_{ij}}\le2$ and $Q_{ij}\ge B(y_{ij})-K$. The grid estimate and a first Borel–Cantelli argument imply almost sure eventual absence of misses across each entire epoch.

**Input from marking.** The hypothesis `hest` requires that absence of misses implies existence of [CapEstimates](lean/IntegralConvergence.lean) almost everywhere. These estimates include a drift lower bound for $S_t$, concentration of the sampled information $F_t$ around $\chi(t-H_t)$, $H_n\le n$, a monotone error radius $r$, and $3r_t+\mathrm{slack}_t\le\chi H_t$ eventually. The events $F_{ij}$ above and the information $F_t$ here are different objects.

**Proved cap implication.** Under those bounds, for every sufficiently late start $n$ and all $t\ge n$,

$$
 S_t-(F_t-F_n)
 \ge \chi(n-H_n+H_t)-2r_t-r_n
 \ge \mathrm{slack}_t .
$$

Thus the probability of ever failing a test from $n$ tends to zero. This uses almost sure eventual control and finite mass. No summability of these failure probabilities is needed.

**Input from likelihoods.** [PrefixEstimates](lean/FiniteLikelihood.lean) requires joint finite-horizon densities, failed sets, consistency with the modified suffix law on every cylinder for sufficiently long horizons, and integrable retained densities with nonnegative one-step defects. The discarded mass is charged under the joint law. For each sufficiently large $n$ the cumulative expected defect at *every* horizon is bounded by $1/(n+1)$. The structure does not require the witness densities to equal the explicit channel products. That identification must be supplied when instantiating the theorem.

**Proved restoration and limit.** Integration over the sampled point restores the discarded density. Telescoping the retained densities yields a cylinder discrepancy at most the failure probability plus $1/(n+1)$. [CylinderLimit](lean/CylinderLimit.lean) extends the bound to measurable events. Lean uses the supremum of the positive part of $Q(E)-P(E)$. For probability measures, complements give the usual supremum of absolute differences. The modified suffix discrepancy tends to zero.

**Input from conditioning.** The reference letters are iid on a countable alphabet with strictly positive singleton masses. The mixed environment law satisfies $\nu\mathbin{\mathrm{bind}}\kappa\ll\mu$. The conditional modified record law is the mixture of the specified exact-environment laws. A coupling of the true and modified records agrees eventually almost surely for almost every parameter.

**Proved conclusion.** [ConvergenceBranch](lean/ConvergenceBranch.lean) combines suffix convergence, absolute continuity, mixing and finite-change saturation. For almost every parameter the true record law is absolutely continuous relative to the reference. Its tail is trivial and its infinite suffix laws converge in total variation to the reference. The latter follows anew for the true law from [SuffixLimit](lean/SuffixLimit.lean).

**Outstanding in the model.** Derive the miss bound from Lemma 18. Prove persistence and counts of marks, predictable masking, concentration, the fresh-multiplier Fourier bound, and coupling over hidden pair splits. For example, an eventual radius $\sqrt t(\log t)^{3/2}$ can absorb random constants in the stated $O(\sqrt t\log t)$ errors. To obtain the deterministic defect budget, if $D_n$ bounds the cumulative cost and $\sum_n(n+1)\mathbb E D_n<\infty$, Markov's inequality and Borel–Cantelli give $D_n\le1/(n+1)$ eventually. These two observations describe the intended application and are not further Lean results.

## 3. Infinite integral, §9.3

**Window inputs.** [RecoveryWindows](lean/PrecisionWindows.lean) requires measurable success events $E_{ij}$, a single-window survival lower bound, a uniform positive fraction surviving the endpoint restrictions, and an upper bound on the joint event via a two-window survival event. For $j\le k$ the joint hazard must be at least $B(y_{ij})-K+c(k-j)$ with $c>0$. Independence of the underlying increments and block measurability and disjointness within each residue class modulo 16 are separate premises.

**Proved recurrence.** The overlap bound decays geometrically in $k-j$. A second-moment estimate handles the dependence within an epoch. A divergent subseries exists on at least one of the sixteen residue classes. Independence on that class gives infinitely many successes almost surely. The proof does not assume independence of overlapping windows or independence after conditioning on scales.

**Transfer inputs.** A measurable map $f$ into parameter and experiment pairs must satisfy $\nu\otimes K\ll\mu\circ f^{-1}$. On an almost sure set, each sufficiently late successful epoch must imply membership of $f(\omega)$ in the specified measurable event $D_i$. Lean transfers recurrence to almost every parameter, then almost surely under its conditional kernel.

**Candidate inputs.** [RecordEstimates](lean/IntegralDivergence.lean) requires finite Borel scores, true early accuracy over all good horizons, late success on the transferred epochs, a threshold bound, a nonresonant upper bound and a resonant mean gap at each positive separation. Crucially, a full-measure set precedes the universal candidate quantifier. A separate summable cover under the reference must contain all late successes. For the reverse inclusion, the joint law of the point and the noise is dominated by the point marginal times a product law. The measurable coding map must preserve eventual equality of the noise at almost every point and agree eventually with the true record.

**Proved identification.** [Competitors](lean/Competitors.lean) excludes every separated alternative by the combined tests. [TailDecoder](lean/TailDecoder.lean) and [CandidateTests](lean/CandidateTests.lean) yield a measurable decoder invariant under finite changes. [RecoveryBranch](lean/RecoveryBranch.lean) also gives the reverse inclusion, that each tail event agrees almost surely with the inverse image of a Borel set of points. Singularity follows from the reference cover. The decoder is for a fixed typical parameter, with no assertion of joint measurability in that parameter.

**Outstanding in the model.** Prove the endpoint and information restrictions, independent-block coupling, deterministic drawdown estimate, candidate counts, nonresonant net estimate, resonant gap and summable cover. Instantiate the joint domination with the comparison scales, the corrected point, residual scales conditional on the bins and channel randomness. A density of the point marginal alone does not give joint domination. The first multiplier must supply a conditional density with the other variables retained. Agreement on tested blocks suffices for crossing transfer. The reverse inclusion separately needs the actual code, since block agreement alone does not imply eventual equality of full records. Finally pass from typical comparison scales to typical bins and undo the comparison-dependent scaling of the point.

## 4. Limits of the certificate

* [NormalizedCycles](lean/NormalizedCycles.lean) derives relative survival from two product bounds, small quadratic error and a discarded error satisfying $\epsilon e^Q\to0$. [EndpointJoint](lean/EndpointJoint.lean) supplies a positive-association argument. The strong approximation, Ornstein–Uhlenbeck hitting and cycle estimates, and endpoint limit law for the walk have not been formalized. These are substantive parts of Lemma 18 and its application.
* No checked declaration here constructs the full multiplier, source, channel and bin experiment and discharges both lists of inputs. The two branches even allow different abstract spaces. The number of Lean declarations cannot measure the fraction of the paper verified.
* The equal-bin nonrecovery argument on the finite side, the density and existence of the corrected point under the relevant hypotheses, and the original source's posterior dimension require separate work. The count bound alone does not ensure the correction product exists.
* The original coverage map records the first 17 checks. This supplement extends that set. The [dependency table](DEPENDENCIES.md) identifies supporting results which are outside the final proof terms.
