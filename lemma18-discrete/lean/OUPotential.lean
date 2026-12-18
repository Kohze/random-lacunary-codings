import PotentialMono

open MeasureTheory Real Set Filter
noncomputable section
namespace Lacunary

theorem ouPotential_zero : ouPotential 0 = 0 := by
  simp [ouPotential,ouPassage]

private lemma d1_abs_bound {x y : ℝ} (hxy : x ≤ y) :
    |deriv ouPotential x| ≤ 6 * exp (y^2/2) := by
  rw [abs_of_nonneg (ouPotential_mono.deriv_nonneg (x := x))]
  exact (ouPotential_mono_d1 hxy).trans ((le_abs_self _).trans (ouPotential_d1 y))

/-- The unbounded negative half-line needs only a linear bound. -/
theorem ouPotential_negative {x : ℝ} (hx : x ≤ 0) :
    |ouPotential x| ≤ 6 * |x| := by
  have h := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ouPotential) (f' := deriv ouPotential) (C := 6)
    (fun t _ => (ouPotential_deriv t).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t ht => by simpa using d1_abs_bound (x := t) (y := 0) ht)
    (show 0 ∈ Iic (0:ℝ) by simp) hx
  simpa [ouPotential_zero] using h

theorem ouPotential_abs {x : ℝ} (hx : 0 ≤ x) :
    |ouPotential x| ≤ 6*x*exp (x^2/2) := by
  have h := (convex_Iic x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ouPotential) (f' := deriv ouPotential) (C := 6*exp (x^2/2))
    (fun t _ => (ouPotential_deriv t).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using d1_abs_bound (x := t) (y := x) ht)
    (show 0 ∈ Iic x from hx) (show x ∈ Iic x by simp)
  simpa [ouPotential_zero,abs_of_nonneg hx,mul_right_comm] using h

/-- The discrepancy of the potential and the normalized scale has
derivative minus the reflected first derivative. -/
theorem ouPotential_error {u : ℝ} (hu : 0 ≤ u) :
    |ouPotential u - 2*√(2*Real.pi)*ouScale u| ≤ 6*u := by
  let F : ℝ → ℝ := fun t => ouPotential t - 2*√(2*Real.pi)*ouScale t
  have hd (x : ℝ) : HasDerivAt F (-(deriv ouPotential (-x))) x := by
    convert (ouPotential_deriv x).fun_sub ((ouScale_derivative x).const_mul (2*√(2*Real.pi))) using 1
    rw [(ouPotential_deriv (-x)).deriv,neg_sq,← potential_mass_reflection x]
    ring
  have h := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun t => -(deriv ouPotential (-t))) (C := 6)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by simpa using d1_abs_bound (neg_nonpos.mpr (show 0 ≤ t from ht)))
    (show 0 ∈ Ici (0:ℝ) by simp) hu
  have h0 : F 0 = 0 := by simp [F,ouPotential_zero,ouScale]
  simpa only [h0, sub_zero, Real.norm_eq_abs,abs_of_nonneg hu] using h

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem ouPotential_integrable (X : Ω → ℝ) {B : ℝ}
    (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ B) :
    Integrable (fun ω => ouPotential (X ω)) P := by
  have hc : Continuous ouPotential := continuous_iff_continuousAt.mpr fun x =>
    (ouPotential_deriv x).continuousAt
  refine Integrable.of_bound (hc.measurable.comp hX).aestronglyMeasurable
    (|ouPotential (-B)| + |ouPotential B|) ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have h₁ := ouPotential_mono (abs_le.mp h).1
    linarith [neg_abs_le (ouPotential (-B)),abs_nonneg (ouPotential B)]
  · have h₂ := ouPotential_mono (abs_le.mp h).2
    linarith [le_abs_self (ouPotential B),abs_nonneg (ouPotential (-B))]

/-- Only the marginal tail of X is used, not an independence assertion
after conditioning on the survival set S. -/
theorem ouPotential_moment (X : Ω → ℝ) {B v b q : ℝ} (S : Set Ω)
    (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ B) (hx : (∫ ω, (X ω)^2 ∂P) = 1)
    (hv : 0 ≤ v) (hvb : v ≤ b) (hS : MeasurableSet S)
    (hcap : ∀ᵐ ω ∂P, ω ∈ S → X ω ≤ b)
    (ht : P.real {ω | v ≤ X ω} ≤ q) :
    |∫ ω in S, ouPotential (X ω) ∂P| ≤ 12 + 6*v*exp (v^2/2) + ouPotential b*q := by
  let A := {ω | v ≤ X ω}
  have ha : MeasurableSet A := measurableSet_le measurable_const hX
  have hi : Integrable (fun ω => (X ω)^2) P := by
    refine Integrable.of_bound ((hX.pow_const 2).aestronglyMeasurable) (B^2) ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 ≤ ouPotential b := ouPotential_zero.symm.le.trans
    (ouPotential_mono (hv.trans hvb))
  let g := fun ω => (6 * (1+(X ω)^2) + 6*v*exp (v^2/2)) +
    A.indicator (fun _ => ouPotential b) ω
  have h₁ : Integrable (fun ω => 6 * (1+(X ω)^2)) P :=
    ((integrable_const _).add hi).const_mul _
  have h₂ : Integrable (fun ω => 6 * (1+(X ω)^2) + 6*v*exp (v^2/2)) P := h₁.add (integrable_const (6*v*exp (v^2/2)))
  have h₃ : Integrable (A.indicator (fun _ => ouPotential b)) P :=
    (integrable_const _).indicator ha
  have hg : Integrable g P := h₂.add h₃
  have hg' : (∫ ω, g ω ∂P) ≤ 12 + 6*v*exp (v^2/2) + ouPotential b*q := by
    unfold g
    rw [integral_add h₂ h₃,integral_add h₁ (integrable_const _),
      integral_const_mul,integral_add (integrable_const _) hi,
      hx,integral_const,integral_const,probReal_univ,
      integral_indicator_const _ ha,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    have ht' : P.real A ≤ q := ht
    linarith only [mul_le_mul_of_nonneg_left ht' hpos]
  rw [← integral_indicator hS,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((ouPotential_integrable P X hX hb).indicator hS).norm hg ?_).trans hg')
  filter_upwards [hcap] with ω h
  have hy : 0 ≤ A.indicator (fun _ => ouPotential b) ω :=
    indicator_nonneg (fun _ _ => hpos) _
  unfold g
  rw [Real.norm_eq_abs]
  by_cases hs : ω ∈ S
  · rw [indicator_of_mem hs]
    rcases le_total (X ω) 0 with hn | hn
    · refine (ouPotential_negative hn).trans ?_
      rw [abs_of_nonpos hn]
      nlinarith [sq_nonneg (X ω+1),sq_nonneg (X ω),show 0 ≤ 6*v*exp (v^2/2) by positivity]
    rw [abs_of_nonneg (ouPotential_zero.symm.le.trans (ouPotential_mono hn))]
    rcases le_total (X ω) v with hl | hl
    · exact (ouPotential_mono hl).trans (((le_abs_self _).trans (ouPotential_abs hv)).trans
        (by linarith [sq_nonneg (X ω)]))
    rw [indicator_of_mem (show ω ∈ A from hl)]
    exact (ouPotential_mono (h hs)).trans (le_add_of_nonneg_left (by positivity))
  rw [indicator_of_notMem hs,abs_zero]
  exact add_nonneg (by positivity) hy

end Lacunary
