import HarmonicEnergy
import WaveResponse
open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- No exchange of an infinite Fourier series with a random integral is
    assumed. The coefficient budget is uniform in the approximation. -/
theorem oscillatory_energy {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    (S : ℕ → Finset ℤ) (hS : ∀ n, ∀ i ∈ S n, i ≠ 0)
    (d : ℕ → ℤ → ℂ) (w : ℤ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ n, ∀ i ∈ S n, ‖d n i‖^2 ≤ |(i:ℝ)| * w i ^ 2)
    {W B : ℝ} (hc : ∀ n, ∑ i ∈ S n, w i ≤ W)
    (hu : ∀ n u, ‖wave (S n) (d n) u‖ ≤ B)
    (s : ℝ) (h : ℝ → ℂ)
    (hl : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), ∀ᵐ y ∂volume.restrict (Set.Ioc 0 R),
      Tendsto (fun n => wave (S n) (d n) (exp s*x*y)) atTop (𝓝 (h (exp s*x*y)))) :
    (∫ x in Set.Ioc a b, ρ x * ‖response R f h s x‖^2) ≤
      W^2 * (M * exp (-s)) * ∫ y in (0:ℝ)..R, ‖f y‖^2 := by
  let μ := volume.restrict (Set.Ioc a b)
  let H := fun n => wave (S n) (d n)
  let U := fun n x => ρ x * ‖response R f (H n) s x‖^2
  let E := ∫ y in (0:ℝ)..R, ‖f y‖^2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hR.le fun _ _ => sq_nonneg _
  have hme (n : ℕ) : Measurable (H n) := by
    unfold H wave phase
    fun_prop
  have hn (n : ℕ) : Integrable (U n) μ ∧
      (∫ x, U n x ∂μ) ≤ W^2 * (M * exp (-s)) * E := by
    have hh := harmonic_energy hR hf hab hm hr hb (S n) (hS n) (d n) w
      (fun i _ => hw i) (hd n) s
    simp only [U,H,wave_response hR hf]
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) (hc n) 2)
      (mul_nonneg hm (exp_pos _).le)) hE)⟩
  refine le_of_tendsto (x:=atTop) (f:=fun n => ∫ x, U n x ∂μ) ?_ (Eventually.of_forall fun n => (hn n).2)
  let C := B * ∫ y in Set.Ioc 0 R, ‖f y‖
  refine tendsto_integral_of_dominated_convergence (fun _ => M*C^2)
    (fun n => (hn n).1.1) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hb] with x hx
    unfold U
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
    exact mul_le_mul hx.2 (pow_le_pow_left₀ (norm_nonneg _)
      (response_bound hR hf (hu n) s x) 2) (sq_nonneg _) hm
  filter_upwards [hl] with x hx
  exact tendsto_const_nhds.mul ((response_limit hR hf (H:=H) hme hu (h:=h)
    (s:=s) (x:=x) hx).norm.pow 2)

end Irregular
