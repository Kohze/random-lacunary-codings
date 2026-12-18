import LocalGenerator
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
namespace Lacunary
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem compact_integrable {x : Ω → ℝ} {B : ℝ} {g : ℝ → ℝ}
    (mx : Measurable x) (hx : ∀ᵐ ω ∂P, |x ω| ≤ B) (hg : Continuous g) :
    Integrable (fun ω => g (x ω)) P := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hg.continuousOn
  refine (integrable_const C).mono' (hg.measurable.comp mx).aestronglyMeasurable ?_
  filter_upwards [hx] with ω hω
  exact hC (x ω) (abs_le.mp hω)

omit [IsProbabilityMeasure P] in
private theorem independent_zero {S : Set Ω} {x z : Ω → ℝ}
    (hS : MeasurableSet S)
    (hi : IndepFun (fun ω => (x ω,S.indicator (fun _ => (1:ℝ)) ω)) z P)
    {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : Integrable (fun ω => f (x ω)) P) (hg : Integrable (fun ω => g (z ω)) P)
    (hz : (∫ ω, g (z ω) ∂P) = 0) :
    IntegrableOn (fun ω => f (x ω) * g (z ω)) S P ∧
      (∫ ω in S, f (x ω) * g (z ω) ∂P) = 0 := by
  have hI : IndepFun (S.indicator (fun ω => f (x ω))) (fun ω => g (z ω)) P := by
    have eq : S.indicator (fun ω => f (x ω)) = (fun p : ℝ × ℝ => f p.1 * p.2) ∘
        (fun ω => (x ω,S.indicator (fun _ => (1:ℝ)) ω)) := by
      ext ω
      by_cases h : ω ∈ S <;> simp [h]
    rw [eq]
    exact hi.comp ((cf.measurable.comp measurable_fst).mul measurable_snd) cg.measurable
  have hi' := hf.indicator hS
  have he : S.indicator (fun ω => f (x ω)*g (z ω)) =
      S.indicator (fun ω => f (x ω)) * (fun ω => g (z ω)) := by
    ext ω
    by_cases h : ω ∈ S <;> simp [h]
  constructor
  · rw [← integrable_indicator_iff hS,he]
    exact hI.integrable_mul hi' hg
  · rw [← integral_indicator hS,he,
      hI.integral_mul_eq_mul_integral hi'.aestronglyMeasurable hg.aestronglyMeasurable,
      hz,mul_zero]



/-- The first and second order random Taylor terms have mean zero
on the previous survival event, thanks to joint independence of the
state and its survival indicator from the fresh increment. -/
theorem expected_generator_error (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} {h R D B : ℝ} (S : Set Ω) (x z : Ω → ℝ) (hS : MeasurableSet S)
    (mx : Measurable x) (mz : Measurable z)
    (hi : IndepFun (fun ω => (x ω,S.indicator (fun _ => (1:ℝ)) ω)) z P)
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hb : ∀ᵐ ω ∂P, |x ω| ≤ B) (hz : ∀ᵐ ω ∂P, |z ω| ≤ R)
    (hx : ∀ᵐ ω ∂P, |x ω| * h ≤ R) (hs : ∀ᵐ ω ∂P, ω ∈ S → x ω ≤ R)
    (ex : (∫ ω, (x ω)^2 ∂P) ≤ 1) (ez : (∫ ω, z ω ∂P) = 0)
    (ez2 : (∫ ω, (z ω)^2 ∂P) = 1)
    (c0 : Continuous F) (c1 : Continuous (deriv F)) (c2 : Continuous (deriv (deriv F)))
    (hODE : ∀ t, deriv (deriv F) t = t * deriv F t + 2)
    (hder : ∀ t ≤ 2*R, DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t ∧
      DifferentiableAt ℝ (deriv (deriv F)) t ∧ |deriv F t| ≤ D ∧
      |deriv (deriv F) t| ≤ D ∧ |deriv (deriv (deriv F)) t| ≤ D) :
    |(∫ ω in S, F (√(1-h^2)*x ω+h*z ω) ∂P) - (∫ ω in S, F (x ω) ∂P) - h^2 * P.real S| ≤
      24*R^3*D*h^3 := by
  let y (ω : Ω) := √(1-h^2)*x ω+h*z ω
  have my : Measurable y := (mx.const_mul _).add (mz.const_mul _)
  have by' : ∀ᵐ ω ∂P, |y ω| ≤ √(1-h^2)*B+h*R := by
    filter_upwards [hb,hz] with ω h₁ h₂
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg hh]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ hh)
  have iy := compact_integrable my by' c0
  have ix := compact_integrable mx hb c0
  have iz := compact_integrable mz hz (continuous_id' : Continuous (fun t : ℝ => t))
  have iz2 : Integrable (fun ω => (z ω)^2) P := compact_integrable mz hz (continuous_id'.pow 2)
  have ix2 : Integrable (fun ω => (x ω)^2) P := compact_integrable mx hb (continuous_id'.pow 2)
  have ez' : (∫ ω, (z ω)^2-1 ∂P) = 0 := by
    rw [integral_sub iz2 (integrable_const _),ez2,integral_const,probReal_univ,one_smul,sub_self]
  obtain ⟨i₁,e₁⟩ := independent_zero hS hi c1 continuous_id'
    (compact_integrable mx hb c1) iz ez
  have cf : Continuous (fun t => deriv (deriv F) t / 2) := c2.div_const _
  have cg : Continuous (fun t : ℝ => t^2-1) := (continuous_id'.pow 2).sub continuous_const
  obtain ⟨i₂,e₂⟩ := independent_zero hS hi cf cg
    (compact_integrable mx hb cf) (compact_integrable mz hz cg) ez'
  let a (ω : Ω) := F (y ω) - F (x ω) - deriv F (x ω) * z ω*h -
    deriv (deriv F) (x ω)/2 * ((z ω)^2-1)*h^2 - h^2
  have i₃ : IntegrableOn a S P := by
    exact ((((iy.integrableOn.sub ix.integrableOn).sub (i₁.mul_const h)).sub
      (i₂.mul_const (h^2))).sub (integrable_const _))
  have aid : (∫ ω in S, a ω ∂P) =
      (∫ ω in S, F (y ω) ∂P) - (∫ ω in S, F (x ω) ∂P) - h^2 * P.real S := by
    unfold a
    erw [integral_sub (((iy.integrableOn.sub ix.integrableOn).sub (i₁.mul_const h)).sub
          (i₂.mul_const (h^2))) (integrable_const _),
        integral_sub ((iy.integrableOn.sub ix.integrableOn).sub (i₁.mul_const h)) (i₂.mul_const (h^2)),
        integral_sub (iy.integrableOn.sub ix.integrableOn) (i₁.mul_const h),
        integral_sub iy.integrableOn ix.integrableOn,integral_mul_const,integral_mul_const,
        e₁,e₂,zero_mul,zero_mul,sub_zero,sub_zero,setIntegral_const,smul_eq_mul,mul_comm (P.real S)]
  let g (ω : Ω) := 12*R^3*D*(1+(x ω)^2)*h^3
  have ig : Integrable g P := (((integrable_const (1:ℝ)).add ix2).const_mul (12*R^3*D)).mul_const _
  have hpos : 0 < R := by linarith
  have hg : (∫ ω, g ω ∂P) ≤ 24*R^3*D*h^3 := by
    unfold g
    rw [integral_mul_const,integral_const_mul,integral_add (integrable_const _) ix2,
      integral_const,probReal_univ,one_smul]
    rw [show 24*R^3*D*h^3 = 12*R^3*D*2*h^3 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have hl : ∀ᵐ ω ∂P, ω ∈ S → |a ω| ≤ g ω := by
    filter_upwards [hz,hx,hs] with ω hz' hx' hs' hω
    exact local_generator_error_weighted hR hD hx' hz' hh hh' (hODE _)
      (fun t ht => hder t (generator_segment hR (hs' hω) hz' hh hh' ht))
  rw [← aid]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on_ae i₃.abs ig.integrableOn hS hl).trans ?_
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun ω => show 0 ≤ g ω by unfold g; positivity)) ig).trans hg

end Lacunary
