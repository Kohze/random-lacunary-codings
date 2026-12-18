import TickQuadrature

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

variable {a b : ℝ} {l n : ℕ} {w : ℝ → ℝ}

/-- Localize quadrature to clocks known to be continuous only in the tail. -/
theorem tick_quadrature_local {A D : ℝ} (hw : ∀ v ≥ log a, ContinuousAt w v) (ha : 0 < a)
    (hl : l = ⌈exp a⌉₊) (hn : n = ⌊exp b⌋₊) (hln : l ≤ n)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hmax : ∀ x ∈ Icc a b, |intensity w x| ≤ A)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |intensity w x - intensity w y| ≤ D * |x-y|) :
    |(∑ j ∈ Finset.Ico l n, intensity w (log j)*tick j) -
      (∫ v in log a..log b, w v)/log 2| ≤ (3*A+(D+A)*b)/l := by
  let W (v : ℝ) := w (max (log a) v)
  have hc : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hw _ (le_max_left (log a) x)).comp (f := fun v => max (log a) v)
      (continuous_const.max continuous_id).continuousAt
  have he (x : ℝ) (hx : x ∈ Icc a b) : intensity W x = intensity w x := by
    simp only [intensity,W,max_eq_right (log_le_log ha hx.1)]
  have hmax' (x : ℝ) (hx : x ∈ Icc a b) : |intensity W x| ≤ A := by
    rw [he x hx]
    exact hmax x hx
  have hlip' (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
      |intensity W x - intensity W y| ≤ D * |x-y| := by
    rw [he x hx,he y hy]
    exact hlip x hx y hy
  have hx := tick_log_mem hl hn l (Finset.mem_Icc.mpr ⟨le_rfl,hln⟩)
  have hint : (∫ v in log a..log b, W v) = (∫ v in log a..log b, w v) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (log_le_log ha (hx.1.trans hx.2))]
    exact fun v hv => congrArg w (max_eq_right hv.1)
  have hsum : (∑ j ∈ Finset.Ico l n, intensity W (log j)*tick j) =
      ∑ j ∈ Finset.Ico l n, intensity w (log j)*tick j :=
    Finset.sum_congr rfl fun j hj => congrArg (· * tick j)
      (he _ (tick_log_mem hl hn j (Finset.Ico_subset_Icc_self hj)))
  rw [← hsum,← hint]
  exact tick_quadrature hc ha hl hn hln hA hD hmax' hlip'

theorem window_nonneg (ha : 0 < a) (hab : a ≤ b) (hw : ∀ v ≥ log a, 1 ≤ w v) :
    0 ≤ (∫ v in log a..log b, w v) / log 2 :=
  div_nonneg (intervalIntegral.integral_nonneg (log_le_log ha hab)
    (fun v hv => zero_le_one.trans (hw v hv.1))) (log_pos (by norm_num)).le

end Lacunary
