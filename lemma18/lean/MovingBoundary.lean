import WindowSchedule
import CycleInputs
import ScaleBarrier

open MeasureTheory ProbabilityTheory Real Finset Set Filter
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : CycleWindow} {A : CycleExperiment P G} {w : ℝ → ℝ}

/-- The OU tail formula, shifted scale bound and mean cycle length
give a relative estimate for each summand of the intensity. -/
theorem one_cycle_error (S : WindowSchedule G w) (R : Regeneration A)
    (hf : G.f = ouBarrier w) {v : ℝ} (hv : |v| = |G.shift|)
    (i : ℕ) (hi : i < G.n) :
    |A.p v i - cycleWeight G w i| ≤ S.rel * cycleWeight G w i := by
  let s := gridSite G i
  have xs : s ∈ Icc G.a (G.b+4*G.d) := S.site_range i hi
  have ha := S.ha.trans_le xs.1
  have hl := log_le_log S.ha xs.1
  have hL := S.high.trans hl
  have hc := S.correction.trans (sqrt_le_sqrt hl)
  obtain ⟨hw,hw'⟩ := S.growth s xs
  have hd := hv.le.trans (S.change s xs)
  have hlo := ouBarrier_lower hL S.hC hc hw hw' hd
  have h := ouBarrier_bound ha hL S.hC hc hw hw' hd
  have hb : G.level i v = ouBarrier w s + v := by rw [CycleWindow.level,hf]; rfl
  have he : A.p v i = ouScale 1 / ouScale (ouBarrier w s + v) := by
    unfold CycleExperiment.p
    rw [hb]
    exact R.tail i hi _ (by linarith only [hlo])
  rw [he]
  have hwgt : cycleWeight G w i = (ouMean / log 2)*(w (log s)/s) := by
    unfold cycleWeight
    rw [R.mean]
  rw [← hwgt] at h
  have hc0 : 0 ≤ S.C := by linarith [S.hC]
  have hl0 : 0 < log G.a := by nlinarith [S.high,S.hC]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (S.weight_bounds i hi).1)
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ hc0 le_rfl (sqrt_pos_of_pos hl0) (sqrt_le_sqrt hl)) (by norm_num)

theorem one_cycle_upper (S : WindowSchedule G w) (R : Regeneration A)
    (hf : G.f = ouBarrier w) {v : ℝ} (hv : |v| = |G.shift|)
    (i : ℕ) (hi : i < G.n) : A.p v i ≤ S.bound := by
  have h := (abs_le.mp (one_cycle_error S R hf hv i hi)).2
  have hh := mul_le_mul_of_nonneg_left (S.weight_bounds i hi).2
    (add_nonneg zero_le_one S.rel_nonneg)
  unfold WindowSchedule.bound
  linarith only [h,hh]

theorem two_cutoff_intensity (S : WindowSchedule G w) (R : Regeneration A)
    (hf : G.f = ouBarrier w) {v : ℝ} (hv : |v| = |G.shift|)
    (k : ℕ) (hk : k = G.m ∨ k = G.n) :
    |(∑ i ∈ range k, A.p v i) - movingHazard G w| ≤ S.error := by
  have hkn : k ≤ G.n := hk.elim (fun h => h ▸ G.order) (fun h => h.le)
  exact accumulated_hazard k _ _ S.rel_nonneg (S.weight_sum k hk)
    (fun i hi => one_cycle_error S R hf hv i (hi.trans_le hkn))

/-- The finite moving-boundary comparison. There are no a priori
estimates of the survival probability, the cycle products or their sums
among the inputs. The probabilistic assumptions are exhibited in
Regeneration, CycleExperiment and PathBudget. -/
theorem moving_boundary_bounds [IsProbabilityMeasure P]
    (S : WindowSchedule G w) (R : Regeneration A) (H : PathBudget A)
    (hf : G.f = ouBarrier w) (hsmall : S.bound ≤ 1/2)
    (e : ℕ → ℝ) (he : ∀ j, G.sample j → |e j| ≤ G.κ) :
    exp (-S.error - 2* (S.bound*(movingHazard G w+S.error))) -
      exceptionCost R H * exp (movingHazard G w) ≤
      P.real (A.walkEvent e) * exp (movingHazard G w) ∧
    P.real (A.walkEvent e) * exp (movingHazard G w) ≤
      exp S.error + exceptionCost R H * exp (movingHazard G w) :=
  finite_walk_bounds A e he S.bound_nonneg hsmall (total_charge R H)
    (one_cycle_upper S R hf (abs_neg G.shift))
    (fun i hi => one_cycle_upper S R hf rfl i (hi.trans_le G.order))
    (two_cutoff_intensity S R hf (abs_neg G.shift) G.n (Or.inr rfl))
    (two_cutoff_intensity S R hf rfl G.m (Or.inl rfl))

end Lacunary
