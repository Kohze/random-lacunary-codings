import DensityTail

open MeasureTheory ProbabilityTheory Real Set
noncomputable section
namespace Irregular

def tailLead : ℝ := (√(2*π))⁻¹
def tailFloor : ℝ := tailLead * exp (-3/2) / 2
def height (i l : ℝ) := √(2*log i - log (log i) + 2*l)

theorem tailLead_pos : 0 < tailLead := by unfold tailLead; positivity
theorem tailFloor_pos : 0 < tailFloor := by unfold tailFloor tailLead; positivity

private theorem normal_density (x : ℝ) :
    gaussianPDFReal 0 1 x = tailLead * exp (-(x^2)/2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, tailLead]

theorem mills_upper {x : ℝ} (hx : 0 < x) :
    normalTail x ≤ tailLead * exp (-(x^2)/2) / x := by
  rw [le_div_iff₀ hx, ← normal_density, ← normal_partial_moment]
  have hm : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable (by norm_num)
  have h := integral_mono_ae (μ := (gaussianReal 0 1).restrict (Ioi x))
    (integrable_const x) hm.integrableOn
    (ae_restrict_mem measurableSet_Ioi |>.mono fun y hy => (show x < y from hy).le)
  rw [setIntegral_const, smul_eq_mul] at h
  exact h

private lemma interval_density {x y : ℝ} (hx : 1 ≤ x) (hy : y ∈ Ioc x (x+1/x)) :
    tailLead * exp (-3/2) * exp (-(x^2)/2) ≤ gaussianPDFReal 0 1 y := by
  have hp : 0 < x := by linarith
  have hsum : (x+1/x)^2 = x^2+2+(1/x)^2 := by field_simp; ring
  have hi : 1/x ≤ 1 := div_le_self zero_le_one hx
  have hb : y^2 ≤ x^2 + 3 := by
    have h := pow_le_pow_left₀ (hp.trans hy.1).le hy.2 2
    nlinarith [show 0 ≤ 1/x by positivity]
  rw [normal_density, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) tailLead_pos.le

/-- A fixed fraction of the upper Mills bound is obtained by retaining
only the interval (x,x + 1/x] inside the tail. -/
theorem mills_lower {x : ℝ} (hx : 1 ≤ x) :
    tailLead * exp (-3/2) * exp (-(x^2)/2) / x ≤ normalTail x := by
  have hp : 0 < x := by linarith
  refine le_trans ?_ (measureReal_mono (μ := gaussianReal 0 1)
    (show Ioc x (x+1/x) ⊆ Ioi x from fun _ h => h.1))
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  let c := tailLead * exp (-3/2) * exp (-(x^2)/2)
  have h := setIntegral_mono_on (μ := volume) (s := Ioc x (x+1/x))
    (f := fun _ => c) (integrableOn_const (by simp))
    (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Ioc (fun y hy => interval_density hx hy)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, add_sub_cancel_left,
    max_eq_left (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  unfold c
  ring

theorem height_ge_sqrt_log {i l : ℝ} (hg : 2 ≤ log i) (hl : 0 ≤ l) :
    √(log i) ≤ height i l := by
  apply Real.sqrt_le_sqrt
  linarith [Real.log_le_sub_one_of_pos (show 0 < log i by linarith)]

theorem height_ge_one {i l : ℝ} (hg : 2 ≤ log i) (hl : 0 ≤ l) :
    1 ≤ height i l :=
  (Real.one_le_sqrt.mpr (by linarith : 1 ≤ log i)).trans (height_ge_sqrt_log hg hl)

theorem height_le_twice_sqrt_log {i l : ℝ} (hg : 2 ≤ log i) (hb : l ≤ log i) :
    height i l ≤ 2 * √(log i) := by
  unfold height
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ log i by linarith)]
  exact ⟨by positivity, by linarith [Real.log_nonneg (show 1 ≤ log i by linarith)]⟩

theorem height_sq {i l : ℝ} (hg : 2 ≤ log i) (hl : 0 ≤ l) :
    (height i l)^2 = 2*log i - log (log i) + 2*l := by
  apply Real.sq_sqrt
  linarith [Real.log_le_sub_one_of_pos (show 0 < log i by linarith)]

theorem height_exp {i l : ℝ} (hi : 0 < i) (hg : 2 ≤ log i) (hl : 0 ≤ l) :
    exp (-((height i l)^2)/2) = √(log i) * exp (-l) / i := by
  have h : exp (log (log i)/2) = √(log i) := by
    have he : exp (log (log i)/2)^2 = log i := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by linarith : 0 < log i)]
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt he)
  rw [height_sq hg hl, show -(2*log i-log (log i)+2*l)/2 =
    log (log i)/2 + -l + -log i by ring, Real.exp_add, Real.exp_add,
    Real.exp_neg (log i), Real.exp_log hi, h, div_eq_mul_inv]

theorem height_tail_upper {i l : ℝ} (hi : 0 < i) (hg : 2 ≤ log i) (hl : 0 ≤ l) :
    normalTail (height i l) ≤ tailLead * exp (-l) / i := by
  have hp := zero_lt_one.trans_le (height_ge_one hg hl)
  refine (mills_upper hp).trans ?_
  have hc := tailLead_pos
  rw [height_exp hi hg hl, div_le_iff₀ hp]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (height_ge_sqrt_log hg hl)
    (by positivity))
  ring

theorem height_tail_lower {i l : ℝ} (hi : 0 < i) (hg : 2 ≤ log i) (hl : 0 ≤ l)
    (hb : l ≤ log i) :
    tailFloor * exp (-l) / i ≤ normalTail (height i l) := by
  have h := height_ge_one hg hl
  refine le_trans ?_ (mills_lower h)
  have hc := tailFloor_pos
  rw [height_exp hi hg hl, le_div_iff₀ (zero_lt_one.trans_le h)]
  refine (mul_le_mul_of_nonneg_left (height_le_twice_sqrt_log hg hb) (by positivity)).trans_eq ?_
  unfold tailFloor
  ring

theorem height_zero_lower {i : ℝ} (hi : 0 < i) (hg : 2 ≤ log i) :
    tailFloor / i ≤ normalTail (height i 0) := by
  simpa using height_tail_lower hi hg le_rfl (by linarith)

theorem outside_tail_upper {i : ℝ} (hi : 0 < i) (hg : 2 ≤ log i) :
    normalTail (√(4*log i)) ≤ tailLead / i^2 := by
  have hp : 1 ≤ √(4*log i) := Real.one_le_sqrt.mpr (by linarith)
  refine (mills_upper (zero_lt_one.trans_le hp)).trans
    ((div_le_self (mul_nonneg tailLead_pos.le (exp_pos _).le) hp).trans_eq ?_)
  rw [Real.sq_sqrt (by linarith : 0 ≤ 4*log i),
    show -(4*log i)/2 = -(log i + log i) by ring, Real.exp_neg, Real.exp_add,
    Real.exp_log hi, div_eq_mul_inv, sq]


theorem height_shift_bound {i l : ℝ} (hg : 2 ≤ log i) (hl : 0 ≤ l) :
    |height i l - height i 0| ≤ l / √(log i) := by
  have hp : 0 < √(log i) := Real.sqrt_pos.mpr (by linarith)
  have h₁ := height_ge_sqrt_log hg hl
  have h₂ := height_ge_sqrt_log hg le_rfl
  have hm : height i 0 ≤ height i l := Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hm), le_div_iff₀ hp]
  have he := height_sq hg hl
  have he' := height_sq hg le_rfl
  nlinarith only [he, he', mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sub_nonneg.mpr hm)]

end Irregular
