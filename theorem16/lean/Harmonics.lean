import PrecisionTest

/-! Moving averages of two oscillating harmonics. Angular frequencies and
phase offsets are expressed in radians. -/
open MeasureTheory Real Set
noncomputable section
namespace Lacunary

def gain (k : ℝ) := sin (k * log 2 / 2) / (k * log 2 / 2)

def harmonic (k φ v : ℝ) := cos (k * (v + log 2 / 2) + φ) / gain k

theorem harmonic_mean {k : ℝ} (hk : k ≠ 0) (hg : gain k ≠ 0) (φ x : ℝ) :
    (∫ v in (x - log 2)..x, harmonic k φ v) = log 2 * cos (k*x+φ) := by
  let F (v : ℝ) := sin (k * (v + log 2 / 2) + φ) / k / gain k
  have hd (v : ℝ) : HasDerivAt F (harmonic k φ v) v := by
    have h := ((((hasDerivAt_id' v).add_const (log 2 / 2)).const_mul k).add_const φ).sin
    unfold F harmonic
    convert (h.div_const k).div_const (gain k) using 1
    field_simp
  have hc : Continuous (harmonic k φ) := by unfold harmonic; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
     (hc.intervalIntegrable _ _)]
  unfold F
  rw [show k * (x+log 2/2)+φ = k*x+φ + k*log 2/2 by ring,
      show k * (x-log 2+log 2/2)+φ = k*x+φ - k*log 2/2 by ring,
      sin_add, sin_sub]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : sin (k*log 2/2) = gain k * (k*log 2/2) := by
    unfold gain
    exact (div_mul_cancel₀ _ (by positivity)).symm
  rw [he]
  field_simp
  ring

def modulation (k l φ c v : ℝ) :=
  1 + c * (2 - harmonic k 0 v - harmonic l φ v)

theorem modulation_mean {k l : ℝ} (hk : k ≠ 0) (hg : gain k ≠ 0)
    (hl : l ≠ 0) (hh : gain l ≠ 0) (φ c x : ℝ) :
    (∫ v in (x - log 2)..x, modulation k l φ c v) / log 2 =
      1 + c * (2 - cos (k*x) - cos (l*x+φ)) := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hi (a b : ℝ) : IntervalIntegrable (harmonic a b) volume (x-log 2) x :=
    (show Continuous (harmonic a b) by unfold harmonic; fun_prop).intervalIntegrable _ _
  have hs := (intervalIntegrable_const (c := (2:ℝ))).sub (hi k 0)
  have ht := hs.sub (hi l φ)
  unfold modulation
  rw [intervalIntegral.integral_add intervalIntegrable_const (ht.const_mul c),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hs (hi l φ),
    intervalIntegral.integral_sub intervalIntegrable_const (hi k 0),
    harmonic_mean hk hg, harmonic_mean hl hh, intervalIntegral.integral_const,
    intervalIntegral.integral_const, add_zero,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

private lemma log_gap {v x : ℝ} (hv : 1 ≤ v) (hle : v ≤ x) (h : x-v ≤ 1) :
    |log v - log x| ≤ 1 := by
  have hp := zero_lt_one.trans_le hv
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log hp hle)),
    ← log_div (hp.trans_le hle).ne' hp.ne']
  have ht := log_le_sub_one_of_pos (div_pos (hp.trans_le hle) hp)
  have he : x/v ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  linarith


/-- Freezing the logarithmic amplitudes inside one window costs a bounded
error for any continuous bounded coefficient. -/
theorem freeze_amplitudes {F : ℝ → ℝ} (hc : Continuous F)
    {K : ℝ} (hK : ∀ v, |F v| ≤ K) (β : ℝ) {x : ℝ} (hx : exp 4 < x) :
    |(∫ v in (x - log 2)..x, F v * log v + β * log (log v)) / log 2 -
      ((∫ v in (x - log 2)..x, F v) / log 2 * log x + β * log (log x))| ≤ K + |β| := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hl : 4 < log x := by simpa using log_lt_log (exp_pos _) hx
  have h5 : 5 < x := by linarith [Real.add_one_le_exp 4]
  let W (v : ℝ) := F v * log v + β * log (log v)
  let A (v : ℝ) := F v * log x + β * log (log x)
  have hc' : Continuous A := by unfold A; fun_prop
  have hw : ContinuousOn W (Set.uIcc (x-log 2) x) := by
    rw [Set.uIcc_of_le (by linarith : x-log 2 ≤ x)]
    have hv (v : ℝ) (hv : v ∈ Icc (x-log 2) x) : 1 < v := by linarith [hv.1]
    have hlog : ContinuousOn log (Icc (x-log 2) x) :=
      continuousOn_id.log fun v h' => (zero_lt_one.trans (hv v h')).ne'
    exact (hc.continuousOn.mul hlog).add (continuousOn_const.mul
      (hlog.log fun v h' => (Real.log_pos (hv v h')).ne'))
  have he : (∫ v in (x - log 2)..x, A v) = log 2 *
      ((∫ v in (x - log 2)..x, F v) / log 2 * log x + β * log (log x)) := by
    unfold A
    rw [intervalIntegral.integral_add ((show Continuous (fun v => F v * log x) from hc.mul continuous_const).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const,smul_eq_mul]
    field_simp
    ring
  have ht : ∀ v ∈ Set.uIoc (x-log 2) x, ‖W v - A v‖ ≤ K + |β| := by
    intro v hv
    rw [Set.uIoc_of_le (by linarith : x-log 2 ≤ x)] at hv
    have hv2 : 2 ≤ v := by linarith [hv.1]
    have h1 := log_gap (v := v) (by linarith) hv.2 (by linarith [hv.1])
    have h2' := log_gap (v := log v) (by linarith [(abs_le.mp h1).1])
      (log_le_log (by linarith) hv.2) (by linarith [(abs_le.mp h1).1])
    rw [Real.norm_eq_abs, show W v - A v = F v * (log v - log x) +
      β * (log (log v) - log (log x)) by unfold W A; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h1).trans (hK v))
      (mul_le_of_le_one_right (abs_nonneg _) h2')
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const ht
  rw [intervalIntegral.integral_sub hw.intervalIntegrable (hc'.intervalIntegrable _ _),
    he,Real.norm_eq_abs,sub_sub_cancel,abs_of_pos hp] at hi
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hi

end Lacunary
