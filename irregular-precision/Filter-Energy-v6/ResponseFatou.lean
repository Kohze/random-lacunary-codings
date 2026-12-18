import HarmonicEnergy
import WaveResponse
import DecayWeight

open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Irregular

private theorem energy_fatou {μ : Measure ℝ} {U : ℕ → ℝ → ℝ} {V : ℝ → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (U n) μ ∧ (∫ x, U n x ∂μ) ≤ C)
    (hp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ U n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (V x))) :
    Integrable V μ ∧ (∫ x, V x ∂μ) ≤ C := by
  have hc : 0 ≤ C := (integral_nonneg_of_ae (hp 0)).trans (hi 0).2
  have hu : liminf (fun n => ∫⁻ x, ‖U n x‖ₑ ∂μ) atTop ≤ ENNReal.ofReal C := by
    refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n).1]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hi n).2
    filter_upwards [hp n] with x hx
    exact abs_of_nonneg hx
  have hv := integrable_of_tendsto hl (fun n => (hi n).1.1)
    (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have he := (lintegral_enorm_le_liminf_of_tendsto hl
    (fun n => (hi n).1.aemeasurable.enorm)).trans hu
  rw [← ofReal_integral_norm_eq_lintegral_enorm hv, ENNReal.ofReal_le_ofReal_iff hc] at he
  exact ⟨hv, (integral_mono hv hv.norm (fun x => le_abs_self (V x))).trans he⟩

/-- A pointwise limit of integrated Fourier responses inherits the energy bound.
    No common pointwise bound on the approximating waves is needed. -/
theorem response_fatou {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    (S : ℕ → Finset ℤ) (hS : ∀ n, ∀ i ∈ S n, i ≠ 0)
    (d : ℤ → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i : ℤ, i ≠ 0 → ‖d i‖ ≤ D / |(i:ℝ)|)
    (s : ℝ) (h : ℝ → ℂ)
    (hl : ∀ x : ℝ, 0 < x →
      Tendsto (fun n => response R f (wave (S n) d) s x) atTop (𝓝 (response R f h s x))) :
    IntegrableOn (fun x => ρ x * ‖response R f h s x‖^2) (Set.Ioc a b) ∧
    (∫ x in Set.Ioc a b, ρ x * ‖response R f h s x‖^2) ≤
      (∑' i : ℤ, decayWeight D i)^2 * (M * exp (-s)) * ∫ y in (0:ℝ)..R, ‖f y‖^2 := by
  obtain ⟨hw,hs⟩ := weight_bounds hD
  let U := fun n x => ρ x * ‖response R f (wave (S n) d) s x‖^2
  refine energy_fatou (U := U) ?_ ?_ ?_
  · intro n
    have hh (i : ℤ) (hi : i ∈ S n) : ‖d i‖^2 ≤ |(i:ℝ)| * decayWeight D i ^ 2 := by
      rw [← weight_square D (hS n i hi)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hd i (hS n i hi)) 2
    have hu := harmonic_energy hR hf hab hm hr hb (S n) (hS n) d (decayWeight D)
      (fun i _ => hw i) hh s
    have he : 0 ≤ ∫ y in (0:ℝ)..R, ‖f y‖^2 :=
      intervalIntegral.integral_nonneg hR.le fun _ _ => sq_nonneg _
    simp only [U,wave_response hR hf]
    exact ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun i _ => hw i)
        (hs.sum_le_tsum (S n) (fun i _ => hw i)) 2) (mul_nonneg hm (exp_pos _).le)) he)⟩
  · exact fun _ => hb.mono fun _ hx => mul_nonneg hx.1 (sq_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact tendsto_const_nhds.mul ((hl x (ha.trans hx.1)).norm.pow 2)

end Irregular
