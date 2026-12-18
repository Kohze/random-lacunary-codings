# Hidden Markov tail supplement

Read Posterior-v4/README.md for the additional theorems, limits and verification commands. The rest of this archive preserves the earlier iid snapshot and its build inputs.

# Start here · Iid classification · 18 December 2026

Read Classification-v1/Endpoint-Classification.pdf for the mathematical argument. The entry point for the manuscript's all-positive-date theorem is Irregular.FullClock.positive_classification in Classification-v1/ClassificationApplication.lean. The fixed-mask iid statement is Irregular.FullClock.masked_classification. See Classification-v1/README.md for definitions, hypotheses, limitations and reproduction. The hidden Markov extension and the remaining explicit examples have separate proof obligations.

The preceding libraries below are included unchanged. Their scope notes refer to the corresponding earlier versions.

# Conditional tail recovery supplement, 18 December 2026

Read Recovery-Reduction-v6/Conditional-Tail-Recovery.pdf. Theorem 7 proves completed-tail measurability for every almost surely convergent centered log position on almost every report fiber under the divergent masked series and the hypotheses stated there. Theorem 8 proves convergence, conditional density and recovery for countable bins with summable squared reset widths. Theorem 9 identifies the entire completed output tail under these hypotheses. Theorem 10 proves tail triviality from divergent sums of cubed cell probabilities, including the nonsummable squared-width case under the reset count cap. Use Recovery-Reduction-v6/README.md for the full proof map and reproduction commands.

The following notes describe the preceding series-test package as it stood before the new supplement.

# Joint verification package, 18 December 2026

Start with Copy-Coupling-v9/Masked-Gaussian-Series-Test.pdf, especially Sections 11, 12 and 16. The Lean declaration Irregular.RowModel.physical_convergence establishes the summability direction of the masked series test for iid multipliers. Section 13 adds the conditional path crossing theorem. Section 14 proves suffix singularity under explicit endpoint estimates. Sections 15 and 16 verify the estimates and conclude conditional singularity for the physical model under the report diameter hypotheses (Irregular.Rows.physical_divergence). Tail recovery remains open in this formalization.

Copy-Coupling-v9/README.md gives the reproduction commands. AUDIT.md in that directory records scope and checks. Filter-Energy-v6/Filter-Energy.pdf describes the earlier conditional reduction. Its open coupling inputs are discharged by the new supplement. Lean-v8 contains the Gaussian series library. Each directory carries a separate checksum manifest. The archive requires the pinned Lean and Mathlib environment.
