# Scope audit of the masked series test

## Result under review

Use RowModel.physical_convergence in application/CouplingApplication.lean. Its score series is maskedMass on the original reset schedule. The hypotheses specify the physical model, two exact first and second moments, side information, the geometric budget and summability. The theorem does not assume a copy process, a Gaussian approximation or an energy bound. The proof checks summability implies the stated conclusion. No numerical procedure for deciding a series is claimed.

For divergence use Rows.physical_divergence in the same file. Its conclusion concerns almost every report and all suffixes simultaneously. It assumes bounded initial log support, support-wise report diameters on every date, monotone reset precision and the model and series hypotheses. Invariance on retained reports by itself would not suffice for divergence. Conversely a diameter bound alone gives no count bound for convergence.

## Verification record

- Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The supplied checker resolves the pinned compiler and leanchecker. The verification log includes hashes, axiom reports and replay lines. All eight applications were rebuilt in dependency order and kernel-replayed in a new temporary directory. The core library used matching precompiled imports. This is not a report of a fresh offline build from the archive.
- The axiom audit permits propext, Classical.choice and Quot.sound. Neither correctness of the human interpretation nor priority in the literature follows from a kernel check.
- The reproducible finite controls use exact arithmetic for 4,356 ordered pairs of distributions and 576 two-date channel experiments. Indexing is checked for every one of 65,536 length-16 observation masks. These controls supplement the general proofs.
- Two separate internal reviews examined the correspondence with the model and the scalar-to-path construction. Another internal review reconstructed the finite-sum estimate from the statement alone. No counterexample emerged. These were AI-assisted internal reviews. External peer review remains outstanding.

## Failure modes examined

1. The one-dimensional quantile argument uses right continuity, including at atoms. The estimate for sums allows a constant depending on the law. It gives no uniform constant as positive variance tends to zero. The zero-variance proof uses almost-sure constancy.
2. Separate endpoint couplings alone need not be consistent across dates. The construction disintegrates over each sum, samples independent rows for disjoint full pieces, and uses extra indices for unmatched dates. Both entire marginal streams have the exact laws. The joint Gaussian sequence may depend on the copied scores. The score law is a product across streams, not a claim of independence of the two physical scores.
3. The physical channel shares a row table when labels agree. Zero channel entries have zero weight in the corresponding information law. Delete zero-mixture letters before forming the reference law. The reference on erased dates is a point mass at an existing letter for the paper's experiment.
4. The first positive physical date is allowed a copying error. The date-zero coordinate in the physical output space is unused for the manuscript. The side information must respect every retained readout fiber pointwise, with bins defined consistently off support. The set of typical side values can depend on the mask.
5. In Section 14 the count is per list of triples. Its log price depends on that list. The reference bound first sums over rounded coordinates at the price of the fixed list, then over the lists. Duplicate records still define a single prediction per distinct date. The witness uses disjoint intervals and positive actual ratios. Neither a jointly measurable selection across all report values nor an effective search procedure is claimed.
6. Two independent AI reviews examined the report and suffix quantifiers, and the false alarm argument. A third reviewer, given a statement alone, exhibited a positive-probability counterexample when the late-start condition is omitted. Section 15 includes it. The formal statement already permits deletion of a path-dependent finite prefix while the observed suffix is fixed. The controls verify the counterexample inequalities and 10,925 signed residual roundings using rational arithmetic.
7. The recovery formula, the divergent tail classification, a hidden Markov result and equivalence of simpler endpoint series to this test remain beyond the current formal proof. These conclusions do not follow just from suffix singularity.
