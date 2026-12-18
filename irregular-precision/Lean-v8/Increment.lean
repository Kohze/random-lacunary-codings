import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Real Set

noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Both one-sided Chernoff estimates use the same variance upper bound.
The Gaussian itself may be degenerate. -/
theorem gaussian_abs_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {v : NNReal} {b V : ℝ} (hb : 0 < b) (hV : 0 < V)
    (hv : (v : ℝ) ≤ V) (hx : HasLaw X (gaussianReal 0 v) μ) :
    μ.real {ω | b < |X ω|} ≤ 2 * exp (-(b^2)/(2*V)) := by
  have hi (t : ℝ) : Integrable (fun ω => exp (t * X ω)) μ := by
    rw [← mgf_pos_iff, mgf_gaussianReal hx]
    exact exp_pos _
  have hq : 0 ≤ b/V := div_nonneg hb.le hV.le
  have he : -(b/V)*b + v*(b/V)^2/2 ≤ -(b^2)/(2*V) := by
    calc
      _ ≤ -(b/V)*b + V*(b/V)^2/2 := by gcongr
      _ = _ := by field_simp; ring
  have hp := measure_ge_le_exp_cgf b hq (hi (b/V))
  have hn := measure_le_le_exp_cgf (-b) (neg_nonpos.mpr hq) (hi (-(b/V)))
  rw [cgf_gaussianReal hx, zero_mul, zero_add] at hp
  rw [cgf_gaussianReal hx, zero_mul, zero_add, neg_sq, neg_mul_neg] at hn
  have hs : {ω | b < |X ω|} ⊆ {ω | b ≤ X ω} ∪ {ω | X ω ≤ -b} := by
    intro ω h
    change b < |X ω| at h
    rcases lt_abs.mp h with h|h
    · exact Or.inl h.le
    · exact Or.inr (by change X ω ≤ -b; linarith)
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (hp.trans (exp_le_exp.mpr he)) (hn.trans (exp_le_exp.mpr he))))

/-- Finite maximum bound for the increment process in the clock comparison.
No assumption about dependence between increments is imposed. -/
theorem gaussian_max_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (D : ℕ → Ω → ℝ) (v : ℕ → NNReal) {b V : ℝ}
    (hb : 0 < b) (hV : 0 < V) (hv : ∀ t ∈ S, (v t : ℝ) ≤ V)
    (hd : ∀ t ∈ S, HasLaw (D t) (gaussianReal 0 (v t)) μ) :
    μ.real {ω | ∃ t ∈ S, b < |D t ω|} ≤ (S.card : ℝ) * 2 * exp (-(b^2)/(2*V)) := by
  have hu : {ω | ∃ t ∈ S, b < |D t ω|} = ⋃ t ∈ S, {ω | b < |D t ω|} := by
    ext ω
    simp
  rw [hu]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ S, 2 * exp (-(b^2)/(2*V)) :=
      Finset.sum_le_sum fun t ht => gaussian_abs_increment μ hb hV (hv t ht) (hd t ht)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Irregular
