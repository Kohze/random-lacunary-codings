import BandEnergy
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section
namespace Irregular

def wave (S : Finset ℤ) (d : ℤ → ℂ) (u : ℝ) :=
  ∑ i ∈ S, d i * phase (i:ℝ) u

def response (R : ℝ) (f h : ℝ → ℂ) (s x : ℝ) :=
  ∫ y in (0:ℝ)..R, h (exp s*x*y) * f y

theorem wave_response {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) (S : Finset ℤ)
    (d : ℤ → ℂ) (s x : ℝ) :
    response R f (wave S d) s x =
      ∑ i ∈ S, d i * bandTransform R f ((i:ℝ)*exp s*x) := by
  have he (i : ℤ) (y : ℝ) : phase i (exp s*x*y) = phase ((i:ℝ)*exp s*x) y := by
    unfold phase
    push_cast
    ring_nf
  simp only [response,wave,Finset.sum_mul,he,bandTransform]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul (d i)
      (fun y => phase ((i:ℝ)*(exp s*x)) y * f y)
  intro i _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
  exact ((modulated_L2 hf ((i:ℝ)*(exp s*x))).integrable one_le_two).const_mul _

theorem response_limit {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {H : ℕ → ℝ → ℂ}
    (hm : ∀ n, Measurable (H n)) {B : ℝ} (hb : ∀ n u, ‖H n u‖ ≤ B)
    {h : ℝ → ℂ} {s x : ℝ}
    (hl : ∀ᵐ y ∂volume.restrict (Set.Ioc 0 R),
      Tendsto (fun n => H n (exp s*x*y)) atTop (𝓝 (h (exp s*x*y)))) :
    Tendsto (fun n => response R f (H n) s x) atTop (𝓝 (response R f h s x)) := by
  simp only [response,intervalIntegral.integral_of_le hR.le]
  refine tendsto_integral_of_dominated_convergence (fun y => B*‖f y‖)
    (fun n => ((hm n).comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ((hf.integrable one_le_two).norm.const_mul _) ?_ ?_
  · intro n
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n _) (norm_nonneg _)
  filter_upwards [hl] with y hy
  exact hy.mul tendsto_const_nhds

theorem response_bound {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ} {h : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R)))
    {B : ℝ} (hb : ∀ u, ‖h u‖ ≤ B) (s x : ℝ) :
    ‖response R f h s x‖ ≤ B * ∫ y in Set.Ioc 0 R, ‖f y‖ := by
  rw [response,intervalIntegral.integral_of_le hR.le,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.integrable one_le_two).norm.const_mul B)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

end Irregular
