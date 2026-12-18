import PotentialCore
import ShiftKernel
open MeasureTheory Real Set Filter
noncomputable section
namespace Lacunary

/-- A half-line Laplace integral for the first derivative. -/
theorem ouPotential_density (x : ℝ) :
    deriv ouPotential x = 2 * ∫ z in Ici (0:ℝ), shiftDensity x z := by
  rw [(ouPotential_deriv x).deriv,shiftDensity_integral]

theorem ouPotential_mono_d1 : Monotone (deriv ouPotential) := by
  intro x y h
  rw [ouPotential_density x,ouPotential_density y]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (shiftDensity_integrable x).integrableOn
      (shiftDensity_integrable y).integrableOn measurableSet_Ici
      (fun _ hz => shiftDensity_mono h hz)) (by norm_num)

private theorem diff_mono {h : ℝ} (hh : 0 ≤ h) :
    Monotone (fun t => deriv ouPotential (t+h) - deriv ouPotential t) := by
  intro x y hxy
  simp only [ouPotential_density,← mul_sub]
  rw [← integral_sub (shiftDensity_integrable (x+h)).integrableOn
    (shiftDensity_integrable x).integrableOn,
    ← integral_sub (shiftDensity_integrable (y+h)).integrableOn
    (shiftDensity_integrable y).integrableOn]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact setIntegral_mono_on
    ((shiftDensity_integrable (x+h)).sub (shiftDensity_integrable x)).integrableOn
    ((shiftDensity_integrable (y+h)).sub (shiftDensity_integrable y)).integrableOn
    measurableSet_Ici (fun _ hz => shiftDensity_diff_mono hxy hz hh)

theorem ouPotential_mono_d2 : Monotone (deriv (deriv ouPotential)) := by
  intro x y h
  let t := y-x
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have hd (z : ℝ) := (ouPotential_equation z).differentiableAt.hasDerivAt
  have ha := (hd (x+t)).comp x ((hasDerivAt_id' x).add_const t)
  have h₁ := (ha.sub (hd x)).deriv
  have h₂ := (diff_mono ht).deriv_nonneg (x := x)
  change 0 ≤ deriv ((deriv ouPotential) ∘ (fun v : ℝ => v+t) - deriv ouPotential) x at h₂
  rw [h₁,mul_one,show x+t = y by unfold t; ring] at h₂
  exact sub_nonneg.mp h₂

private lemma d1_nonneg (x : ℝ) : 0 ≤ deriv ouPotential x :=
  ouPotential_mono.deriv_nonneg

private lemma d2_nonneg (x : ℝ) : 0 ≤ deriv (deriv ouPotential) x :=
  ouPotential_mono_d1.deriv_nonneg

private lemma d3_nonneg (x : ℝ) : 0 ≤ deriv (deriv (deriv ouPotential)) x :=
  ouPotential_mono_d2.deriv_nonneg

/-- The uniform bound only requires an upper cap on the argument. -/
theorem ouPotential_derivatives {x B : ℝ} (hB : 0 ≤ B) (hx : x ≤ B) :
    |deriv ouPotential x| ≤ 14*(1+B)^2*exp (B^2/2) ∧
    |deriv (deriv ouPotential) x| ≤ 14*(1+B)^2*exp (B^2/2) ∧
    |deriv (deriv (deriv ouPotential)) x| ≤ 14*(1+B)^2*exp (B^2/2) := by
  have hd₁ := ouPotential_d1 B
  have hd₂ := ouPotential_d2 B
  rw [abs_of_nonneg hB] at hd₂
  have h1 : deriv ouPotential x ≤ 14*(1+B)^2*exp (B^2/2) :=
    (ouPotential_mono_d1 hx).trans ((le_abs_self _).trans (hd₁.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le)))
  have h2 : deriv (deriv ouPotential) x ≤ 14*(1+B)^2*exp (B^2/2) :=
    (ouPotential_mono_d2 hx).trans ((le_abs_self _).trans (hd₂.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le)))
  rw [abs_of_nonneg (d1_nonneg _),abs_of_nonneg (d2_nonneg _)]
  refine ⟨h1,h2,?_⟩
  rcases le_total x 0 with h | h
  · rw [abs_of_nonneg (d3_nonneg x),(ouPotential_third x).deriv]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h (d2_nonneg x))).trans h1
  have h3 := ouPotential_d3 x
  rw [abs_of_nonneg h] at h3
  refine h3.trans ?_
  gcongr

end Lacunary
