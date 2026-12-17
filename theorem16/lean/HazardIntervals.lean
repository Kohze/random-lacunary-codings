import GridOscillation

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

/-- The integrated hazard on the log-log time scale. -/
def windowHazard (w : ℝ → ℝ) (a b : ℝ) : ℝ := (∫ x in a..b, w x) / log 2

private lemma split_hazard_integral {w : ℝ → ℝ} (hw : Continuous w) (a b t : ℝ) :
    (∫ x in a..b, w x) = (∫ x in a..t, w x) + (∫ x in t..b, w x) :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)).symm

private lemma hazard_integral_upper {w : ℝ → ℝ} (hw : Continuous w) {a b k : ℝ}
    (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, w x ≤ k) :
    (∫ x in a..b, w x) ≤ (b - a) * k := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => k) hab
    (hw.intervalIntegrable _ _) intervalIntegrable_const hg
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

/-- The gain in hazard is linear in the separation d of two grid indices.
The same estimate holds at d = 0. -/
theorem overlap_hazard_lower {w : ℝ → ℝ} (hw : Continuous w) {y z s u c r d : ℝ}
    (hs : 0 ≤ s) (hyz : y ≤ z) (hc : 0 ≤ c) (hd : r * d ≤ (z - y) * u)
    (hleft : ∀ x ∈ Icc (y - log 2 - s) (y - log 2), 0 ≤ w x)
    (hright : ∀ x ∈ Icc y z, c * u ≤ w x) :
    logWindow w y + c * r / log 2 * d ≤ windowHazard w (y - log 2 - s) z := by
  have h1 := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self _ hs) hleft
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => c * u)
    hyz intervalIntegrable_const
    (hw.intervalIntegrable _ _) hright
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  unfold logWindow windowHazard
  rw [div_mul_eq_mul_div, ← add_div, split_hazard_integral hw _ z y,
    split_hazard_integral hw (y - log 2 - s) y (y - log 2)]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith [mul_le_mul_of_nonneg_left hd hc]

/-- Extending the left edge by at most C/u costs bounded hazard. -/
theorem single_hazard_upper {w : ℝ → ℝ} (hw : Continuous w) {y s u M C : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsize : s ≤ C / u)
    (hg : ∀ x ∈ Icc (y - log 2 - s) (y - log 2), w x ≤ M * u) :
    windowHazard w (y - log 2 - s) y ≤ logWindow w y + M * C / log 2 := by
  have h1 := hazard_integral_upper hw (sub_le_self _ hs) hg
  have h2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hu).mp hsize) hM
  unfold windowHazard logWindow
  rw [← add_div, split_hazard_integral hw (y - log 2 - s) y (y - log 2)]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith

/-- The two omitted pieces of the shorter window cost at most M C / log 2
in total. Only an upper bound on the omitted pieces is required. -/
theorem short_hazard_lower {w : ℝ → ℝ} (hw : Continuous w) {y l r u M C : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (hl : 0 ≤ l) (hr : 0 ≤ r) (hsize : l + r ≤ C / u)
    (hleft : ∀ x ∈ Icc (y - log 2) (y - log 2 + l), w x ≤ M * u)
    (hright : ∀ x ∈ Icc (y - r) y, w x ≤ M * u) :
    logWindow w y - M * C / log 2 ≤ windowHazard w (y - log 2 + l) (y - r) := by
  have h1 := hazard_integral_upper hw (le_add_of_nonneg_right hl) hleft
  have h2 := hazard_integral_upper hw (sub_le_self _ hr) hright
  have h3 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hu).mp hsize) hM
  unfold logWindow windowHazard
  rw [← sub_div, split_hazard_integral hw _ y (y - log 2 + l),
    split_hazard_integral hw (y - log 2 + l) y (y - r)]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith

private lemma neg_log_one_sub {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    0 ≤ -log (1 - t) ∧ -log (1 - t) ≤ 2 * t := by
  have hp : 0 < 1 - t := by linarith
  refine ⟨neg_nonneg.mpr (log_nonpos hp.le (sub_le_self _ ht)), ?_⟩
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hp]
  nlinarith

/-- Explicit displacements of the endpoints for the two choices of exponents.
The extended window uses 1/2 - 1/u and the shorter one uses 1/2 + 3/u
and 1 - 1/u. The displacements are measured from the standard window. -/
theorem hazard_shift_bounds {u : ℝ} (hu : 4 ≤ u) :
    0 ≤ -log (1 - 2 / u) ∧ -log (1 - 2 / u) ≤ 4 / u ∧
    0 ≤ log (1 + 6 / u) ∧ 0 ≤ -log (1 - 1 / u) ∧
    log (1 + 6 / u) + -log (1 - 1 / u) ≤ 8 / u := by
  have hp : 0 < u := by linarith
  have h1 := neg_log_one_sub (t := 1 / u) (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  have h2 := neg_log_one_sub (t := 2 / u) (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  have h3 := log_le_sub_one_of_pos (by positivity : 0 < 1 + 6 / u)
  refine ⟨h2.1, h2.2.trans_eq (by ring), log_nonneg (le_add_of_nonneg_right (by positivity)), h1.1, ?_⟩
  exact (add_le_add h3 h1.2).trans_eq (by ring)

end Lacunary
