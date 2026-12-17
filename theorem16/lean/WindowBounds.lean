import NormalizedCycles
import Epochs
open MeasureTheory ProbabilityTheory Set Real Filter Finset
noncomputable section
namespace Lacunary

/-- The probability exponent for one window can be offset by a bounded
amount, which is absorbed once, independently of the epoch. -/
theorem survival_upper {p Q b K : ℝ} (h : p * exp Q ≤ 2) (ha : b - K ≤ Q) :
    p ≤ 2 * exp K * exp (-b) := by
  apply le_of_mul_le_mul_right _ (exp_pos Q)
  refine h.trans ?_
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by linarith))

theorem survival_lower {p Q b K : ℝ} (h : 1/2 ≤ p * exp Q) (ha : Q ≤ b+K) :
    (1/2) * exp (-K) * exp (-b) ≤ p := by
  apply le_of_mul_le_mul_right _ (exp_pos Q)
  refine le_trans ?_ h
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))

theorem overlap_upper {p Q b K c : ℝ} {d : ℕ}
    (h : p * exp Q ≤ 2) (ha : b - K + c*d ≤ Q) :
    p ≤ 2 * exp K * exp (-b) * exp (-c) ^ d := by
  have hh := survival_upper (b := b+c*d) (K := K) h (by linarith)
  rw [mul_assoc, ← exp_nat_mul, ← exp_add,
      show -b + (d:ℝ) * -c = -(b+c*d) by ring]
  exact hh

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem summable_probabilities {F : ℕ → Set Ω} (h : Summable (fun i => μ.real (F i))) :
    ∑' i, μ (F i) ≠ ⊤ := by
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using h.tsum_ofReal_ne_top

/-- Section 9.2. No independence of the failure events is needed. -/
theorem eventually_all_windows (n : ℕ → ℕ) (F : ℕ → ℕ → Set Ω)
    (b Q : ℕ → ℕ → ℝ) (K : ℝ)
    (hF : ∀ i j, j < n i → μ.real (F i j) * exp (Q i j) ≤ 2)
    (hQ : ∀ i j, j < n i → b i j - K ≤ Q i j)
    (hs : Summable (fun i => ∑ j ∈ range (n i), exp (-b i j))) :
    ∀ᵐ x ∂μ, ∀ᶠ i in atTop, ∀ j < n i, x ∉ F i j := by
  have hu : Summable (fun i => μ.real (epoch n F i)) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hs.mul_left (2 * exp K))
    intro i
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum (fun j hj => survival_upper (hF i j (mem_range.mp hj)) (hQ i j (mem_range.mp hj)))
  filter_upwards [ae_eventually_notMem (summable_probabilities μ hu)] with x hx
  filter_upwards [hx] with i hi
  exact fun j hj hj' => hi (mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,hj'⟩)

/-- The reference measure charges no record passing infinitely many
summably rare tests. No measurability of a candidate selector is required. -/
theorem singular_from_tests (ν : Measure Ω) (T : ℕ → Set Ω)
    (h : Summable (fun i => μ.real (T i)))
    (hs : ∀ᵐ x ∂ν, ∃ᶠ i in atTop, x ∈ T i) : ν ⟂ₘ μ := by
  have ht := measure_limsup_atTop_eq_zero (summable_probabilities μ h)
  have hc : ν (limsup T atTop)ᶜ = 0 := by
    rw [ae_iff] at hs
    simpa only [Set.compl_def,
      mem_limsup_iff_frequently_mem] using hs
  exact Measure.MutuallySingular.mk hc ht (fun x _ => or_iff_not_imp_left.mpr
    (fun hx => by simpa using hx))

end Lacunary
