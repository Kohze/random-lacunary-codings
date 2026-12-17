import IntegralEpochs
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

/-- Average over a window of length log 2 ending at x. -/
def logWindow (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ v in (x - log 2)..x, w v) / log 2

/-- Only the endpoint values of the schedule enter the derivative. -/
theorem logWindow_derivative {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    HasDerivAt (logWindow w) ((w x - w (x - log 2)) / log 2) x := by
  let F (z : ℝ) := ∫ v in (0 : ℝ)..z, w v
  have hd (z : ℝ) : HasDerivAt F (w z) z :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have he : logWindow w = fun z => (F z - F (z - log 2)) / log 2 := by
    funext z
    unfold logWindow F
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable 0 (z - log 2)) (hw.intervalIntegrable (z - log 2) z),
      add_sub_cancel_left]
  have hd' := (hd (x - log 2)).comp x ((hasDerivAt_id' x).sub_const (log 2))
  rw [mul_one] at hd'
  rw [he]
  exact ((hd x).sub hd').div_const _

/-- On a grid with inverse logarithmic spacing, logarithmic growth of w
on the enlarged epoch gives a uniform bound on the oscillation of its average. -/
theorem logWindow_oscillation {w : ℝ → ℝ} (hw : Continuous w)
    {a b L M d x y : ℝ} (hL : 1 < L) (hM : 0 ≤ M)
    (hg : ∀ v ∈ Icc (a - log 2) b, |w v| ≤ M * log L)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : |x - y| ≤ d / log L) :
    |logWindow w x - logWindow w y| ≤ 2 * M * d / log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_pos hL
  have hb (v : ℝ) (hv : v ∈ Icc a b) :
      ‖(w v - w (v - log 2)) / log 2‖ ≤ 2 * M * log L / log 2 := by
    have h1 := hg v ⟨le_trans (sub_le_self _ hp.le) hv.1, hv.2⟩
    have h2 := hg (v - log 2) ⟨sub_le_sub hv.1 le_rfl, (sub_le_self _ hp.le).trans hv.2⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hp.le
  have ht := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (logWindow_derivative hw z).hasDerivWithinAt) hb hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

/-- Integral test directly in terms of w. Samples may be rounded down by up
to one unit provided their distance to each cell point remains at most
d divided by the logarithm of that point. -/
theorem logWindow_grid_iff {a h c C M d : ℝ} (ha : 1 < a) (hh : 0 < h) (hc : 0 < c)
    {w : ℝ → ℝ} (hw : Continuous w) (hM : 0 ≤ M) (ha' : 0 < a - 1 - log 2)
    (hg : ∀ v ∈ Ici (a - 1 - log 2), |w v| ≤ M * log v)
    (m : ℕ → ℕ) (t y : ℕ → ℕ → ℝ)
    (hstart : ∀ i : ℕ, t i 0 = a + i * h)
    (hend : ∀ i : ℕ, t i (m i) = a + (i + 1 : ℝ) * h)
    (hstep : ∀ i j, j < m i → t i j < t i (j + 1))
    (hcell : ∀ i j, j < m i → ∀ x ∈ Ioc (t i j) (t i (j + 1)),
      c ≤ (t i (j + 1) - t i j) * log x ∧ (t i (j + 1) - t i j) * log x ≤ C ∧
      a - 1 ≤ y i j ∧ y i j ≤ x ∧ (x - y i j) * log x ≤ d) :
    IntegrableOn (rate (logWindow w)) (Ioi a) ↔
      Summable (fun i => ∑ j ∈ Finset.range (m i), exp (-logWindow w (y i j))) := by
  have hB : Continuous (logWindow w) :=
    continuous_iff_continuousAt.mpr fun x => (logWindow_derivative hw x).continuousAt
  refine epoch_grid_iff (C := C) (K := 2 * M * d / log 2) ha hh hc hB.continuousOn
    m t y hstart hend hstep ?_
  intro i j hj x hx
  obtain ⟨hl, hr, hy, hyx, hd⟩ := hcell i j hj x hx
  have ht (k : ℕ) (hk : k ≤ m i) : a ≤ t i k := by
    induction k with
    | zero =>
      rw [hstart]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep i k hk).le
  have hx1 := ha.trans ((ht j hj.le).trans_lt hx.1)
  refine ⟨hl, hr, logWindow_oscillation hw hx1 hM (a := a - 1) (b := x)
    ?_ ⟨hy.trans hyx, le_rfl⟩ ⟨hy, hyx⟩ ?_⟩
  · intro v hv
    exact (hg v hv.1).trans (mul_le_mul_of_nonneg_left (log_le_log (ha'.trans_le hv.1) hv.2) hM)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (le_div_iff₀ (log_pos hx1)).mpr hd

end Lacunary
