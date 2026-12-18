import GeneralGrowth
import GeneralEarly
import EqualTotals

open Real Filter Finset
noncomputable section
namespace Irregular

/-- Outside a fixed late band, the count discrepancy is smaller than a
    quarter of the reset drift. The scale factor K is uniform in the date. -/
theorem general_early_rough (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O : Set ℕ) {I θ d C K : ℝ} (hi : 0 < I) (hd : 0 < d) (hC : 1 ≤ C) (hk : 1 ≤ K)
    (hb : 8*I*C*√c ≤ d*√K)
    (ho : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t) :
    ∀ᶠ i in atTop, ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
      t ∉ lateBand K (lastDate q i) →
      I*((observationCount O t:ℝ)-θ*t) ≤ d*(q.s i:ℝ)/4 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ho
  have hp := zero_lt_one.trans_le hk
  have hp' := zero_lt_one.trans_le hC
  filter_upwards [general_size q hc hr, general_growth q hc hr, eventually_ge_atTop T,
    eventually_gt_atTop 1] with i hs hg hiT hip t ht hn hout
  have h₁ : 1 ≤ t := (block_bounds q i).1.trans_le ht
  have he : K * (t:ℝ) < lastDate q i := lt_of_not_ge
    (fun h => hout (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hn⟩,h⟩))
  have hw : √K * √(t:ℝ) ≤ √(lastDate q i:ℝ) := by
    rw [← Real.sqrt_mul hp.le]
    exact Real.sqrt_le_sqrt he.le
  have hlog : 0 ≤ log (i:ℝ) := Real.log_nonneg (by exact_mod_cast hip.le)
  have hu : roughRate t ≤ 2*√(log (i:ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hlog]
    exact ⟨by positivity,by linarith [(hg.2 t ht hn).2]⟩
  have hδ := (abs_le.mp (hT t (hiT.trans ((q.mono.id_le i).trans ht)))).2
  have hcost : √K * (√(t:ℝ) * roughRate t) ≤ 2 * (√c * (q.s i:ℝ)) := by
    calc
      _ = roughRate t * (√K * √(t:ℝ)) := by ring
      _ ≤ (2*√(log (i:ℝ))) * √(lastDate q i:ℝ) :=
        mul_le_mul hu hw (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs.1 zero_le_two
  apply le_of_mul_le_mul_left _ (show 0 < 4*d*√K by positivity)
  calc
    _ ≤ 4*d*√K * (I*(C*√(t:ℝ)*roughRate t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ hi.le) (by positivity)
    _ = 4*d*I*C * (√K * (√(t:ℝ) * roughRate t)) := by ring
    _ ≤ 4*d*I*C * (2 * (√c*(q.s i:ℝ))) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (8*I*C*√c) * (d*(q.s i:ℝ)) := by ring
    _ ≤ (d*√K) * (d*(q.s i:ℝ)) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

/-- A single cutoff for the deterministic drift bound and the early
    crossing series. Increasing the late-band factor preserves both. -/
theorem general_cutoff {c I d C τ : ℝ} (a : ℝ) (hc : 0 < c) (hi : 0 < I) (hd : 0 < d)
    (hC : 1 ≤ C) (ht : 0 < τ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → 1 ≤ K ∧
      8*I*C*√c ≤ d*√K ∧ 64*c*(a^2+τ^2) ≤ d^2*K := by
  let D := 8*I*C*√c/d
  let V := 64*c*(a^2+τ^2)/d^2
  have hp := zero_lt_one.trans_le hC
  have hD : 0 < D := by unfold D; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨1 + D^2 + V, ?_⟩
  intro K hK
  have hK₁ : 1 ≤ K := by linarith [sq_nonneg D]
  have hK₂ : D^2 ≤ K := by linarith
  have hK₃ : V ≤ K := by linarith [sq_nonneg D]
  refine ⟨hK₁, ?_, ?_⟩
  · rw [mul_comm d, ← div_le_iff₀ hd]
    exact (Real.le_sqrt hD.le (zero_le_one.trans hK₁)).mpr hK₂
  · rw [mul_comm (d^2), ← div_le_iff₀ (by positivity)]
    exact hK₃

end Irregular
