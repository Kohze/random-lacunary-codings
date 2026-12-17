# Adversarial checks

These controls distinguish a proof that needs its hypotheses from an accidental success of a test harness. The actual counterexamples below show that the modified statements are false. A failed compilation alone would show only that the original proof no longer works.

## 1. Support under a finite change

In `finiteChange_ac`, replace positive singleton masses by finite singleton masses. On a two-letter alphabet, take every coordinate law to be the point mass at zero. Let Y be the all-zero sequence and let X start with one and then agree with Y. The cylinder with first coordinate one has reference mass zero and X-mass one. Eventual equality cannot restore absolute continuity without support.

## 2. Discarded mass

Remove ε from the conclusion of `stopped_likelihood_bound`. Take a uniform reference on two words, full density (2, 0), and identically zero retained density and defects. Set ε = 1 and δ = 0. On the first word the restored mass is 1, whereas the proposed bound is 1/2. This also explains why the loss must be controlled under the sampled law.

## 3. Sign of the overlap penalty

In `overlap_upper`, change the lower bound on Q from b − K + cd to b − K − cd. With b = c = d = p = 1 and Q = K = 0, the modified hypotheses hold. The conclusion becomes 1 ≤ 2 exp(−2), which fails. A sign error would destroy the geometric decay used in the second-moment estimate.

## 4. Divergence on a residue class

Replace nonsummability by summability in `divergent_residue`. With w identically zero and modulus 16, all sixteen subseries converge. Independence along a residue class has no force unless that class also carries enough probability.

## 5. Identification from a Borel test

In `conditional_decoder`, replace “z equals the true value” by “z equals itself”. Let X be constant, Z a fair coin taking real values 0 and 1, and D the whole product. Every candidate passes. A function of X is constant almost surely and cannot recover Z.

## What the script tests

For each case, [review.py](review.py) changes one substring of a theorem statement and keeps its proof. It drops declarations following the target to avoid downstream errors. Each unchanged source must compile. Each modified source must fail with a diagnostic in the proof. [The transcript](review-log.txt) records the outcomes. The examples above are mathematical checks written in prose.

These checks do not test whether a published probability model satisfies the inputs to the two branch theorems. In particular, a valid conditional implication may have hypotheses that are harder to establish than its conclusion. See the [obligation map](FORMALIZATION.md).
