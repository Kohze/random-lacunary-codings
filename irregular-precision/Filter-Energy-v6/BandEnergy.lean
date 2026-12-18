import SampledEnergy

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

theorem continuous_band {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) : Continuous (bandTransform R f) := by
  unfold bandTransform
  simp only [intervalIntegral.integral_of_le hR.le]
  refine continuous_of_dominated (fun w => (modulated_L2 hf w).aestronglyMeasurable)
    (fun w => ae_of_all _ fun x => ?_) (hf.integrable one_le_two).norm (ae_of_all _ fun x => ?_)
  · simp [phase_norm]
  · unfold phase
    fun_prop

theorem tile_bound {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) {R E : ℝ}
    (hR : 0 < R) (N : ℕ) (hp : ∀ w : ℝ, ∑ n ∈ range N, g (w+n/R) ≤ R*E) :
    (∫ w in a..a+N/R, g w) ≤ E := by
  let d := fun n : ℕ => a+n/R
  have he (n : ℕ) : (∫ w in d n..d (n+1), g w) =
      ∫ w in a..a+1/R, g (w+n/R) := by
    rw [intervalIntegral.integral_comp_add_right]
    unfold d
    push_cast
    ring_nf
  have ht := intervalIntegral.sum_integral_adjacent_intervals (a:=d) (n:=N)
    (fun k _ => hg.intervalIntegrable (μ:=volume) (d k) (d (k+1)))
  have hd : d 0 = a := by simp [d]
  rw [hd] at ht
  have hi (n : ℕ) : Continuous fun w : ℝ => g (w+n/R) := hg.comp (continuous_id.add continuous_const)
  have hu : Continuous fun w : ℝ => ∑ n ∈ range N, g (w+n/R) :=
    continuous_finsetSum _ fun n _ => hi n
  change (∫ w in a..d N, g w) ≤ E
  rw [← ht]
  simp_rw [he]
  rw [← intervalIntegral.integral_finsetSum (f:=fun (n : ℕ) w => g (w+n/R))
    (fun n _ => (hi n).intervalIntegrable _ _)]
  apply (intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr hR])
    (hu.intervalIntegrable _ _) (intervalIntegrable_const (c:=R*E))
    (fun w _ => hp w)).trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [add_sub_cancel_left]
  field_simp

theorem band_plancherel {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (hab : a ≤ b) :
    (∫ w in a..b, ‖bandTransform R f w‖^2) ≤ ∫ x in (0:ℝ)..R, ‖f x‖^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)*R)
  have hb : b ≤ a+N/R := by linarith [(lt_div_iff₀ hR).mpr hN]
  have hg := (continuous_band hR hf).norm.pow 2
  apply (intervalIntegral.integral_mono_interval le_rfl hab hb
    (ae_of_all _ fun _ => sq_nonneg _) (hg.intervalIntegrable _ _)).trans
  exact tile_bound hg a hR N (fun w => sampled_energy hR hf w N)

end Irregular
