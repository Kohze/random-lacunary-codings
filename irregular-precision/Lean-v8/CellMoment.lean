import Events

open MeasureTheory Set Real Finset
noncomputable section
namespace Irregular

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem weighted_hit_inequality (s : Finset ι) (E : ι → Set Ω) (A : Set Ω)
    (hA : MeasurableSet A) (hm : ∀ i ∈ s, MeasurableSet (E i))
    (hs : ∀ i ∈ s, E i ⊆ A) (K : ℝ) :
    2*K*(∑ i ∈ s, μ.real (E i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) + K^2 * μ.real A := by
  let Y (x : Ω) : ℝ := ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) x
  let Z (x : Ω) : ℝ := ∑ i ∈ s, ∑ j ∈ s, (E i ∩ E j).indicator (1 : Ω → ℝ) x
  have hi {u : Set Ω} (h : MeasurableSet u) : Integrable (u.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator h
  have hY : Integrable Y μ := integrable_finsetSum s fun i h => hi (hm i h)
  have hZ : Integrable Z μ := integrable_finsetSum s fun i h =>
    integrable_finsetSum s fun j g => hi ((hm i h).inter (hm j g))
  have he (x : Ω) : Z x = Y x ^ 2 := by
    unfold Z Y
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi' : x ∈ E i <;> by_cases hj' : x ∈ E j <;> simp [indicator, hi', hj']
  have hpoint (x : Ω) :
      2*K*Y x ≤ Z x + K^2 * A.indicator (1 : Ω → ℝ) x := by
    rw [he]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,Pi.one_apply]
      nlinarith [sq_nonneg (K-Y x)]
    have hy : Y x = 0 := Finset.sum_eq_zero fun i h =>
      indicator_of_notMem (fun h' => hx (hs i h h')) _
    simp [hy,hx]
  have h := integral_mono (hY.const_mul (2*K)) (hZ.add ((hi hA).const_mul (K^2))) hpoint
  have hy : ∫ x, Y x ∂μ = ∑ i ∈ s, μ.real (E i) := by
    unfold Y
    rw [integral_finsetSum s (fun i hi' => hi (hm i hi'))]
    exact Finset.sum_congr rfl fun i h => integral_indicator_one (hm i h)
  have hz : ∫ x, Z x ∂μ = ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
    unfold Z
    rw [integral_finsetSum s (fun i hi' => integrable_finsetSum s
      (fun j hj => hi ((hm i hi').inter (hm j hj))))]
    refine Finset.sum_congr rfl fun i h => ?_
    rw [integral_finsetSum s (fun j hj => hi ((hm i h).inter (hm j hj)))]
    exact Finset.sum_congr rfl fun j g => integral_indicator_one ((hm i h).inter (hm j g))
  rwa [integral_const_mul,hy,integral_add' hZ ((hi hA).const_mul (K^2)),hz,
    integral_const_mul,integral_indicator_one hA] at h

omit [IsProbabilityMeasure μ] in
theorem ordered_moment_upper (s : Finset ι) (E : ι → Set Ω) (level : ι → ℤ)
    (w : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, (∑ j ∈ s.filter (fun j => level i ≤ level j),
      μ.real (E i ∩ E j)) ≤ C*w i) :
    (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) ≤ 2*C*(∑ i ∈ s, w i) := by
  let f (i j : ι) := if level i ≤ level j then μ.real (E i ∩ E j) else 0
  have H : (∑ i ∈ s, ∑ j ∈ s, f i j) ≤ C * ∑ i ∈ s, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    simpa only [f,Finset.sum_filter] using h i hi
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      unfold f
      rw [Set.inter_comm (E j) (E i)]
      split_ifs <;> first | omega | linarith [show 0 ≤ μ.real (E i ∩ E j) from measureReal_nonneg]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => f j i)]
      linarith

theorem weighted_cell_bound (s : Finset ι) (E : ι → Set Ω) (A : Set Ω)
    (hA : MeasurableSet A) (hm : ∀ i ∈ s, MeasurableSet (E i))
    (hs : ∀ i ∈ s, E i ⊆ A) (level : ι → ℤ) (w : ι → ℝ)
    {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hl : ∀ i ∈ s, b * w i ≤ μ.real (E i))
    (hu : ∀ i ∈ s, (∑ j ∈ s.filter (fun j => level i ≤ level j),
      μ.real (E i ∩ E j)) ≤ R*w i) :
    (∑ i ∈ s, w i) ≤ (2*R/b)^2 / (2*R) * μ.real A := by
  let K := 2*R/b
  have hK : 0 < K := by unfold K; positivity
  have hp := weighted_hit_inequality μ s E A hA hm hs K
  have h₂ := ordered_moment_upper μ s E level w R hu
  have h₁ := Finset.sum_le_sum hl
  rw [← Finset.mul_sum] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁ hK.le
  rw [← mul_assoc,show K*b = 2*R from div_mul_cancel₀ _ hb.ne'] at h₃
  change _ ≤ K^2/(2*R)*μ.real A
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end Irregular
