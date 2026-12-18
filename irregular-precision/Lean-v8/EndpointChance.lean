import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A strict saving in the exponent absorbs the linear factor in the
mean estimate. Dependence between the endpoint errors is unrestricted. -/
theorem endpoint_summable (E : ℕ → Ω → ℝ) {C p q : ℝ} (hp : p < q)
    (hi : ∀ l, Integrable (E l) μ) (hn : ∀ l ω, 0 ≤ E l ω)
    (he : ∀ l, (∫ ω, E l ω ∂μ) ≤ C * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*p)) :
    Summable fun l : ℕ => μ.real {ω | (2:ℝ)^((l:ℝ)*q) ≤ E l ω} := by
  let r := (2:ℝ)^(p-q)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable fun l : ℕ => C * ((l:ℝ)+1) * r^l := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
    simp only [pow_one] at h
    refine ((h.add (summable_geometric_of_lt_one hr.le hr')).mul_left C).congr ?_
    intro l
    ring
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ hgeom
  intro l
  have hu := (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hn l))
    (hi l) ((2:ℝ)^((l:ℝ)*q))).trans (he l)
  refine (le_div_iff₀' (by positivity : 0 < (2:ℝ)^((l:ℝ)*q))).mpr hu |>.trans_eq ?_
  unfold r
  rw [mul_div_assoc, ← Real.rpow_sub (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), ← mul_sub, mul_comm (l:ℝ)]

theorem endpoint_eventually [IsFiniteMeasure μ] (E : ℕ → Ω → ℝ) {C : ℝ}
    (hi : ∀ l, Integrable (E l) μ) (hn : ∀ l ω, 0 ≤ E l ω)
    (he : ∀ l, (∫ ω, E l ω ∂μ) ≤ C * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(29/80))) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, E l ω ≤ (2:ℝ)^((l:ℝ)*(21/50)) := by
  have hs := (endpoint_summable μ E (show (29:ℝ)/80 < 21/50 by norm_num)
    hi hn he).tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  filter_upwards [ae_eventually_notMem hs] with ω h
  filter_upwards [h] with l hl
  exact le_of_not_ge hl

/-- Summing over the pieces of a block adds their exponents, with no
independence or centering assumption. -/
theorem endpoint_pieces_mean (S : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hcard : ∀ l, ((S l).card : ℝ) ≤ C * (2:ℝ)^((l:ℝ)*(3/20)))
    (hi : ∀ l, ∀ i ∈ S l, Integrable (X l i) μ)
    (he : ∀ l, ∀ i ∈ S l, (∫ ω, X l i ω ∂μ) ≤ C * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(17/80)))
    (l : ℕ) :
    (∫ ω, ∑ i ∈ S l, X l i ω ∂μ) ≤ C^2 * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(29/80)) := by
  rw [integral_finsetSum _ (hi l)]
  refine (sum_le_sum (he l)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hcard l) (by positivity)).trans_eq ?_
  rw [show (l:ℝ)*(29/80) = l*(3/20) + l*(17/80) by ring, Real.rpow_add (by norm_num)]
  ring

theorem endpoint_pieces_eventually [IsFiniteMeasure μ] (S : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hcard : ∀ l, ((S l).card : ℝ) ≤ C * (2:ℝ)^((l:ℝ)*(3/20)))
    (hi : ∀ l, ∀ i ∈ S l, Integrable (X l i) μ)
    (hn : ∀ l, ∀ i ∈ S l, ∀ ω, 0 ≤ X l i ω)
    (he : ∀ l, ∀ i ∈ S l, (∫ ω, X l i ω ∂μ) ≤ C * ((l:ℝ)+1) * (2:ℝ)^((l:ℝ)*(17/80))) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, (∑ i ∈ S l, X l i ω) ≤ (2:ℝ)^((l:ℝ)*(21/50)) :=
  endpoint_eventually μ (fun l ω => ∑ i ∈ S l, X l i ω)
    (fun l => integrable_finsetSum _ (hi l))
    (fun l ω => sum_nonneg fun i h => hn l i h ω)
    (endpoint_pieces_mean μ S X hC hcard hi he)

end Irregular
