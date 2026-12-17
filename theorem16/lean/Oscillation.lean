import PrecisionTest

/-! Exact cancellation over windows of length log 2. Clipping below 2
makes the formula continuous everywhere and does not change any tested window. -/
open MeasureTheory Real Set
noncomputable section
namespace Lacunary

def schedule (δ β v : ℝ) : ℝ :=
  (1 + δ * sin (2 * π / log 2 * v)) * log (max v 2) + β * log (log (max v 2))

def windowMean (δ β x : ℝ) : ℝ :=
  (∫ v in (x - log 2)..x, schedule δ β v) / log 2

private lemma sch_cont (δ β : ℝ) : Continuous (schedule δ β) := by
  have hc : Continuous (fun v : ℝ => log (max v 2)) :=
    (continuous_id.max continuous_const).log fun v =>
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_right v _)).ne'
  have hc' : Continuous (fun v : ℝ => log (log (max v 2))) :=
    hc.log fun v => (Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le (le_max_right _ _))).ne'
  have hs : Continuous (fun v : ℝ => 1 + δ * sin (2 * π / log 2 * v)) := by fun_prop
  exact (hs.mul hc).add (continuous_const.mul hc')

theorem windowMean_continuous (δ β : ℝ) : Continuous (windowMean δ β) := by
  have hi : ∀ a b, IntervalIntegrable (schedule δ β) volume a b :=
    fun a b => (sch_cont δ β).intervalIntegrable a b
  have h := intervalIntegral.continuous_primitive hi 0
  have he : windowMean δ β = fun x =>
      ((∫ v in (0:ℝ)..x, schedule δ β v) -
        (∫ v in (0:ℝ)..(x-log 2), schedule δ β v)) / log 2 := by
    funext x
    unfold windowMean
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (x-log 2)) (hi (x-log 2) x)]
    ring
  rw [he]
  exact (h.sub (h.comp (continuous_id.sub continuous_const))).div_const _

private lemma sine_cancel (x : ℝ) :
    (∫ v in (x - log 2)..x, sin (2 * π / log 2 * v)) = 0 := by
  let k := 2 * π / log 2
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hk : 0 < k := by unfold k; positivity
  have hd (v : ℝ) : HasDerivAt (fun t => -cos (k*t) / k) (sin (k*v)) v := by
    convert (((hasDerivAt_id' v).const_mul k).cos.neg.div_const k) using 1
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x-log 2) (b := x) (fun v _ => hd v)
    ((show Continuous (fun v : ℝ => sin (k*v)) by fun_prop).intervalIntegrable _ _)
  rw [show k*(x-log 2) = k*x-2*π by
    rw [mul_sub]; unfold k; field_simp, Real.cos_sub_two_pi,sub_self] at h
  exact h

private lemma log_gap {v x : ℝ} (hv : 1 ≤ v) (hle : v ≤ x) (h : x-v ≤ 1) :
    |log v - log x| ≤ 1 := by
  have hp := zero_lt_one.trans_le hv
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log hp hle)),
    ← log_div (hp.trans_le hle).ne' hp.ne']
  have ht := log_le_sub_one_of_pos (div_pos (hp.trans_le hle) hp)
  have he : x/v ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

theorem windowMean_error (δ β : ℝ) {x : ℝ} (hx : exp 4 < x) :
    |windowMean δ β x - (log x + β * log (log x))| ≤ 1 + |δ| + |β| := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hl : 4 < log x := by simpa using log_lt_log (exp_pos _) hx
  have h5 : 5 < x := by linarith [Real.add_one_le_exp 4]
  let D := log x + β * log (log x)
  let A (v : ℝ) := D + δ * log x * sin (2 * π / log 2 * v)
  have hc : Continuous A := by unfold A; fun_prop
  have he : (∫ v in (x - log 2)..x, A v) = log 2 * D := by
    unfold A
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun v : ℝ => δ * log x * sin (2 * π / log 2 * v)) by
        fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sine_cancel,smul_eq_mul]
    ring
  have ht : ∀ v ∈ Set.uIoc (x-log 2) x, ‖schedule δ β v - A v‖ ≤ 1 + |δ| + |β| := by
    intro v hv
    rw [Set.uIoc_of_le (by linarith : x-log 2 ≤ x)] at hv
    have hv2 : 2 ≤ v := by linarith [hv.1]
    have h1 := log_gap (v := v) (by linarith) hv.2 (by linarith [hv.1])
    have h2' := log_gap (v := log v) (by linarith [(abs_le.mp h1).1])
      (log_le_log (by linarith) hv.2) (by linarith [(abs_le.mp h1).1])
    let z := sin (2 * π / log 2 * v)
    have hz : |1 + δ * z| ≤ 1 + |δ| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one,abs_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    rw [Real.norm_eq_abs, show schedule δ β v - A v =
      (1+δ*z) * (log v - log x) + β * (log (log v) - log (log x)) by
        unfold schedule A D z; rw [max_eq_left hv2]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h1).trans hz)
      (mul_le_of_le_one_right (abs_nonneg _) h2')
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const ht
  rw [intervalIntegral.integral_sub ((sch_cont δ β).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),he,Real.norm_eq_abs,sub_sub_cancel,abs_of_pos hp] at hi
  unfold windowMean
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hi

theorem oscillatory_test (δ β : ℝ) :
    IntegrableOn (rate (windowMean δ β)) (Ioi (exp 4)) ↔ 2 < β :=
  critical_integrability (Real.one_lt_exp_iff.mpr (by norm_num))
    (windowMean_continuous δ β).measurable (fun _ hx => windowMean_error δ β hx)

end Lacunary
