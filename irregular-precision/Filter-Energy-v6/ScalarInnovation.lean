import StreamBlock

open MeasureTheory Real
noncomputable section
namespace Irregular

def scalarResponse (f W : ℝ → ℝ) (s x : ℝ) :=
  ∫ u, f u * (W (exp (s+u)*x) - 1)

theorem scalarResponse_dummy (f : ℝ → ℝ) (s x : ℝ) :
    scalarResponse f (fun _ => 1) s x = 0 := by
  simp [scalarResponse]

/-- Real form of the oscillatory estimate. At every positive multiplier
    the inner integral defining the response is an integrable product. -/
theorem scalar_oscillation {a b R C : ℝ} {ρ f W : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable (fun u => f u ^ 2))
    (hz : ∀ u, u ∉ Set.Icc (-R) R → f u = 0)
    (ho : OscillationBound a b ρ (fun v => ((W v-1:ℝ):ℂ)) C) (s : ℝ) :
    (∀ x : ℝ, 0 < x → Integrable (fun u => f u * (W (exp (s+u)*x) - 1))) ∧
    IntegrableOn (fun x => ρ x * scalarResponse f W s x ^ 2) (Set.Ioc a b) ∧
    (∫ x in Set.Ioc a b, ρ x * scalarResponse f W s x ^ 2) ≤
      C * exp R * ∫ u, (exp (-s/2)*f u)^2 := by
  have he (x : ℝ) : logSignal (fun u => (f u:ℂ)) (fun v => ((W v-1:ℝ):ℂ)) s x =
      fun u => ((f u * (W (exp (s+u)*x) - 1) : ℝ) : ℂ) := by
    funext u
    simp only [logSignal,Complex.ofReal_mul,mul_comm]
  have ht := ho.2 R s (fun u => (f u:ℂ)) (Complex.measurable_ofReal.comp hf)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi)
    (fun u hu => by simp [hz u hu])
  simp only [he,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  refine ⟨?_,ht.2.1,ht.2.2.trans_eq ?_⟩
  · intro x hx
    simpa using (ht.1 x hx).re
  simp_rw [mul_pow]
  rw [integral_const_mul,show exp (-s/2)^2 = exp (-s) by
    rw [sq,← exp_add]; congr 1; ring]
  ring

theorem scalar_innovation_full (m : Measure ℝ) {a b R C : ℝ} {ρ f W : ℝ → ℝ}
    (ha : 0 < a) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : m = (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hf : Measurable f) (hi : Integrable (fun u => f u ^ 2))
    (hz : ∀ u, u ∉ Set.Icc (-R) R → f u = 0)
    (ho : OscillationBound a b ρ (fun v => ((W v-1:ℝ):ℂ)) C) (s : ℝ) :
    (∀ᵐ x ∂m, Integrable (fun u => f u * (W (exp (s+u)*x) - 1))) ∧
    Integrable (fun x => scalarResponse f W s x ^ 2) m ∧
    (∫ x, scalarResponse f W s x ^ 2 ∂m) ≤ C * exp R * ∫ u, (exp (-s/2)*f u)^2 := by
  have ht := scalar_oscillation hf hi hz ho s
  have hfin : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (ρ x)).toReal • scalarResponse f W s x ^ 2)
      =ᵐ[volume.restrict (Set.Ioc a b)] (fun x => ρ x * scalarResponse f W s x ^ 2) := by
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hn x),smul_eq_mul]
  constructor
  · rw [hm]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ht.1 x (ha.trans hx.1)
  rw [hm,integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal hfin,
    integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal hfin,
    integral_congr_ae he]
  exact ⟨ht.2.1.congr he.symm,ht.2.2⟩

theorem scalar_innovation (m : Measure ℝ) {a b R C : ℝ} {ρ f W : ℝ → ℝ}
    (ha : 0 < a) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : m = (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hf : Measurable f) (hi : Integrable (fun u => f u ^ 2))
    (hz : ∀ u, u ∉ Set.Icc (-R) R → f u = 0)
    (ho : OscillationBound a b ρ (fun v => ((W v-1:ℝ):ℂ)) C) (s : ℝ) :
    Integrable (fun x => scalarResponse f W s x ^ 2) m ∧
    (∫ x, scalarResponse f W s x ^ 2 ∂m) ≤ C * exp R * ∫ u, (exp (-s/2)*f u)^2 :=
  (scalar_innovation_full m ha hr hn hm hf hi hz ho s).2

end Irregular
