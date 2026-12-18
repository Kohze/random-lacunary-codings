import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Real Set
noncomputable section
namespace Irregular

/-- Density of the logarithm of a positive multiplier. -/
def logDensity (ρ : ℝ → ℝ) (u : ℝ) := exp u * ρ (exp u)

theorem logDensity_measurable {ρ : ℝ → ℝ} (hr : Measurable ρ) :
    Measurable (logDensity ρ) :=
  Real.measurable_exp.mul (hr.comp Real.measurable_exp)

theorem logDensity_integrable {ρ : ℝ → ℝ} (hi : Integrable ρ) :
    Integrable (logDensity ρ) := by
  have hu : IntegrableOn ρ (exp '' (univ : Set ℝ)) := hi.integrableOn
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn] at hu
  unfold logDensity
  simpa only [integrableOn_univ,abs_of_pos (exp_pos _),smul_eq_mul] using hu

theorem logDensity_bounds {ρ : ℝ → ℝ} {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M) (hs : ∀ x, x ∉ Icc a b → ρ x = 0) (u : ℝ) :
    0 ≤ logDensity ρ u ∧ logDensity ρ u ≤ b*M := by
  refine ⟨mul_nonneg (exp_pos _).le (hb _).1,?_⟩
  by_cases he : exp u ∈ Icc a b
  · exact mul_le_mul he.2 (hb _).2 (hb _).1 (ha.le.trans hab)
  rw [logDensity,hs _ he,mul_zero]
  exact mul_nonneg (ha.le.trans hab) ((hb 0).1.trans (hb 0).2)

/-- Changing coordinates preserves the actual probability of every bin. -/
theorem log_bin_mass {ρ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hs : ∀ x, x ∉ Icc a b → ρ x = 0) {B : Set ℝ} (hB : MeasurableSet B) :
    (∫ u in exp ⁻¹' B, logDensity ρ u) = ∫ x in B, ρ x := by
  have he := integral_image_eq_integral_abs_deriv_smul (hB.preimage Real.measurable_exp)
    (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn ρ
  simp only [image_preimage_eq_inter_range,Real.range_exp,abs_of_pos (exp_pos _),
    smul_eq_mul] at he
  unfold logDensity
  rw [← he,inter_comm,← Measure.restrict_restrict measurableSet_Ioi]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hs x fun h => hx (ha.trans_le h.1))

theorem log_density {ρ : ℝ → ℝ} {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : Measurable ρ) (hi : Integrable ρ) (hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M)
    (hs : ∀ x, x ∉ Icc a b → ρ x = 0) (hn : (∫ x, ρ x) = 1) :
    Measurable (logDensity ρ) ∧ Integrable (logDensity ρ) ∧
    (∀ u, 0 ≤ logDensity ρ u ∧ logDensity ρ u ≤ b*M) ∧
    (∫ u, logDensity ρ u) = 1 := by
  refine ⟨logDensity_measurable hr, logDensity_integrable hi, logDensity_bounds ha hab hb hs, ?_⟩
  simpa only [preimage_univ,setIntegral_univ,hn] using log_bin_mass ha hs MeasurableSet.univ

theorem log_bins_disjoint {B D : Set ℝ} (hd : Disjoint B D) :
    Disjoint (exp ⁻¹' B) (exp ⁻¹' D) := Disjoint.preimage exp hd

theorem log_bins_pairwise {ι : Type*} {B : ι → Set ℝ}
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Pairwise (fun i j => Disjoint (exp ⁻¹' B i) (exp ⁻¹' B j)) :=
  fun _ _ hij => log_bins_disjoint (hd hij)

end Irregular
