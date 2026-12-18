import Mathlib.Probability.StrongLaw

/-! A dependent-event criterion for the masked Gaussian windows.
No independence hypothesis is used. -/
open MeasureTheory Filter Set Real
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The normalized failure probability costs at most C divided by the mean
when the second moment differs from the mean squared by at most C times the mean. -/
theorem event_void_bound (E : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (S : Finset ℕ) {C m : ℝ} (hmass : m = ∑ i ∈ S, μ.real (E i)) (hpos : 0 < m)
    (h2 : (∑ i ∈ S, ∑ j ∈ S, μ.real (E i ∩ E j)) ≤ m^2 + C * m) :
    m * μ.real (⋃ i ∈ S, E i)ᶜ ≤ C := by
  let F := (⋃ i ∈ S, E i)ᶜ
  have hf : MeasurableSet F := (S.measurableSet_biUnion fun i _ => hm i).compl
  let Y (x : Ω) : ℝ := ∑ i ∈ S, (E i).indicator (1 : Ω → ℝ) x
  let Z (x : Ω) : ℝ := ∑ i ∈ S, ∑ j ∈ S, (E i ∩ E j).indicator (1 : Ω → ℝ) x
  have hi {s : Set Ω} (hs : MeasurableSet s) : Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hs
  have hY : Integrable Y μ := integrable_finsetSum S fun i _ => hi (hm i)
  have hZ : Integrable Z μ := integrable_finsetSum S fun i _ =>
    integrable_finsetSum S fun j _ => hi ((hm i).inter (hm j))
  have hEY : (∫ x, Y x ∂μ) = m := by
    unfold Y
    rw [integral_finsetSum S (fun i _ => hi (hm i)), hmass]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hm i)
  have hEZ : (∫ x, Z x ∂μ) ≤ m^2 + C * m := by
    unfold Z
    rw [integral_finsetSum S (fun i _ =>
      integrable_finsetSum S fun j _ => hi ((hm i).inter (hm j)))]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h2
    rw [integral_finsetSum S (fun j _ => hi ((hm i).inter (hm j)))]
    exact Finset.sum_le_sum fun j _ => (integral_indicator_one ((hm i).inter (hm j))).le
  have hpoint (x : Ω) : 2*m*Y x + m^2 * F.indicator (1 : Ω → ℝ) x ≤ Z x + m^2 := by
    have he : Z x = Y x ^ 2 := by
      unfold Z Y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi' : x ∈ E i <;> by_cases hj' : x ∈ E j <;> simp [indicator, hi', hj']
    rw [he]
    by_cases hx : x ∈ F
    · have hy : Y x = 0 := Finset.sum_eq_zero fun i h => indicator_of_notMem
        (fun h' => hx (mem_iUnion₂.mpr ⟨i,h,h'⟩)) _
      simp [hy, hx]
    · simp only [indicator_of_notMem hx, mul_zero, add_zero]
      nlinarith [sq_nonneg (Y x - m)]
  have h := integral_mono ((hY.const_mul (2*m)).add ((hi hf).const_mul (m^2)))
    (hZ.add (integrable_const (m^2))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (hY.const_mul (2*m)) ((hi hf).const_mul (m^2)), integral_const_mul,
    integral_const_mul, integral_indicator_one hf, hEY, integral_add hZ (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  change m * μ.real F ≤ C
  apply le_of_mul_le_mul_left _ hpos
  linarith

/-- Almost-sure equivalence between infinitely many hits and divergence of the
sum of probabilities, assuming linear excess second moment on finite intervals. -/
theorem frequent_iff_divergent_of_second_moment (E : ℕ → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) {C : ℝ}
    (h2 : ∀ a b : ℕ, let S := Finset.Ico a b
                      let m := ∑ i ∈ S, μ.real (E i)
                      (∑ i ∈ S, ∑ j ∈ S, μ.real (E i ∩ E j)) ≤ m^2 + C * m) :
    ∀ᵐ x ∂μ, (∃ᶠ i in atTop, x ∈ E i) ↔ ¬ Summable (fun i => μ.real (E i)) := by
  by_cases hs : Summable (fun i => μ.real (E i))
  · have hts := hs.tsum_ofReal_ne_top
    simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hts
    filter_upwards [ae_eventually_notMem hts] with x hx
    exact ⟨fun h => False.elim (h hx), fun h => False.elim (h hs)⟩
  · suffices hh : ∀ᵐ x ∂μ, ∀ a : ℕ, ∃ i ≥ a, x ∈ E i by
      filter_upwards [hh] with x hx
      exact ⟨fun _ => hs, fun _ => frequently_atTop.mpr hx⟩
    apply ae_all_iff.mpr
    intro a
    rw [ae_iff, ← measureReal_eq_zero_iff]
    let F := {x | ¬ ∃ i ≥ a, x ∈ E i}
    change μ.real F = 0
    by_contra hne
    have hf : 0 < μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    let p (i : ℕ) := μ.real (E i)
    have ht : Tendsto (fun b : ℕ => ∑ i ∈ Finset.range b, p i) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => measureReal_nonneg)).mp hs
    obtain ⟨b,hb,ha⟩ := ((ht.eventually (eventually_gt_atTop
      ((∑ i ∈ Finset.range a, p i) + max 0 (C / μ.real F)))).and (eventually_ge_atTop a)).exists
    let m := ∑ i ∈ Finset.Ico a b, p i
    have hg : max 0 (C / μ.real F) < m := by
      unfold m
      rw [Finset.sum_Ico_eq_sub p ha]
      linarith
    have hm' := (le_max_left _ _).trans_lt hg
    have hl := (div_lt_iff₀ hf).mp ((le_max_right _ _).trans_lt hg)
    have hsub : F ⊆ (⋃ i ∈ Finset.Ico a b, E i)ᶜ := by
      intro x hx hx'
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx'
      exact hx ⟨i,(Finset.mem_Ico.mp hi).1,hi'⟩
    exact hl.not_ge ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hm'.le).trans
      (event_void_bound μ E hm _ rfl hm' (h2 a b)))


/-- A summable lag envelope can be used with multiple tests in each epoch.
The finite-fiber hypothesis is uniform over all finite selections of tests. -/
theorem lag_row_bound (epoch : ℕ → ℕ) (ρ : ℕ → ℝ) {B : ℕ}
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ B)
    (hρ : ∀ d, 0 ≤ ρ d) (hs : Summable ρ) (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S, ρ ((epoch i - epoch j) + (epoch j - epoch i)) ≤
      (B : ℝ) * (2 * ∑' d, ρ d) := by
  let T := S.image epoch
  let f (k : ℕ) := (epoch i - k) + (k - epoch i)
  have left : InjOn f ↑(T.filter (· ≤ epoch i)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    unfold f at hxy
    omega
  have right : InjOn f ↑(T.filter (fun k => ¬k ≤ epoch i)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    unfold f at hxy
    omega
  have half (U : Finset ℕ) (hu : InjOn f ↑U) :
      ∑ k ∈ U, ρ (f k) ≤ ∑' d, ρ d := by
    rw [← Finset.sum_image hu]
    exact hs.sum_le_tsum _ (fun d _ => hρ d)
  have all : ∑ k ∈ T, ρ (f k) ≤ 2 * ∑' d, ρ d := by
    rw [← Finset.sum_filter_add_sum_filter_not T (· ≤ epoch i), two_mul]
    exact add_le_add (half _ left) (half _ right)
  have him : ∀ j ∈ S, epoch j ∈ T := fun _ hj => Finset.mem_image_of_mem epoch hj
  change ∑ j ∈ S, ρ (f (epoch j)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' him (fun k => ρ (f k))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left all (Nat.cast_nonneg B))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB S k)) (hρ _)

omit [IsProbabilityMeasure μ] in
/-- Derivation of the linear excess second moment from a one-sided covariance
bound. The diagonal is included and may be handled with a lag-zero weight of one. -/
theorem event_second_moment_of_rows (E : ℕ → Set Ω) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (sym : ∀ i j, w i j = w j i)
    (S : Finset ℕ) {C : ℝ} (row : ∀ i, ∑ j ∈ S, w i j ≤ C)
    (cov : ∀ i j, μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
      w i j * √(μ.real (E i) * μ.real (E j))) :
    (∑ i ∈ S, ∑ j ∈ S, μ.real (E i ∩ E j)) ≤
      (∑ i ∈ S, μ.real (E i))^2 + C * ∑ i ∈ S, μ.real (E i) := by
  let p (i : ℕ) := μ.real (E i)
  let f (i j : ℕ) := w i j * p i / 2
  have hp (i : ℕ) : 0 ≤ p i := measureReal_nonneg
  have bound (i j : ℕ) : μ.real (E i ∩ E j) ≤ p i * p j + f i j + f j i := by
    have hh : √(p i * p j) ≤ (p i + p j)/2 := by
      rw [Real.sqrt_mul (hp i)]
      nlinarith [sq_nonneg (√(p i)-√(p j)), Real.sq_sqrt (hp i), Real.sq_sqrt (hp j)]
    have h := (cov i j).trans (mul_le_mul_of_nonneg_left hh (hw i j))
    change μ.real (E i ∩ E j) - p i * p j ≤ _ at h
    unfold f
    rw [sym j i]
    linarith
  have hrow : (∑ i ∈ S, ∑ j ∈ S, f i j) ≤ C * (∑ i ∈ S, p i) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    unfold f
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (row i) (hp i)) (by norm_num)
  refine le_trans (Finset.sum_le_sum (s := S) fun i _ =>
      Finset.sum_le_sum (s := S) fun j _ => bound i j) ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  have hm : (∑ i ∈ S, ∑ j ∈ S, p i * p j) = (∑ i ∈ S, p i)^2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hm]
  change _ ≤ (∑ i ∈ S, p i)^2 + C * ∑ i ∈ S, p i
  linarith

/-- Dependent Borel–Cantelli for the Gaussian-window argument. The estimate
is conditional on a covariance envelope with summable decay in the epoch lag. -/
theorem frequent_iff_divergent_of_lag (E : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (epoch : ℕ → ℕ) (ρ : ℕ → ℝ) {B : ℕ}
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ B)
    (hρ : ∀ d, 0 ≤ ρ d) (hs : Summable ρ)
    (cov : ∀ i j, μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
      ρ ((epoch i - epoch j) + (epoch j - epoch i)) * √(μ.real (E i) * μ.real (E j))) :
    ∀ᵐ x ∂μ, (∃ᶠ i in atTop, x ∈ E i) ↔ ¬ Summable (fun i => μ.real (E i)) := by
  let w (i j : ℕ) := ρ ((epoch i - epoch j) + (epoch j - epoch i))
  have sym (i j : ℕ) : w i j = w j i := by unfold w; rw [add_comm]
  apply frequent_iff_divergent_of_second_moment μ E hm (C := (B : ℝ) * (2 * ∑' d, ρ d))
  intro a b
  exact event_second_moment_of_rows μ E w (fun _ _ => hρ _) sym (Finset.Ico a b)
    (lag_row_bound epoch ρ hB hρ hs _) cov


/-- In particular the manuscript's lag factor C(1+d)r^d is summable.
The rate r can be chosen as the inverse square root of two. -/
theorem frequent_iff_divergent_geometric (E : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (epoch : ℕ → ℕ) {B : ℕ}
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ B)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (cov : ∀ i j, let d := (epoch i - epoch j) + (epoch j - epoch i)
                  μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
                    (C * ((1 + (d:ℝ)) * r ^ d)) * √(μ.real (E i) * μ.real (E j))) :
    ∀ᵐ x ∂μ, (∃ᶠ i in atTop, x ∈ E i) ↔ ¬ Summable (fun i => μ.real (E i)) := by
  let ρ (d : ℕ) := C * ((1 + (d:ℝ)) * r ^ d)
  have hn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr]; exact hr'
  have hs : Summable ρ := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    have h0 := summable_geometric_of_norm_lt_one hn
    simpa only [ρ, add_mul, one_mul, pow_one] using (h0.add h1).mul_left C
  exact frequent_iff_divergent_of_lag μ E hm epoch ρ hB
    (fun d => by unfold ρ; positivity) hs cov

/-- Transfer the Gaussian event test to actual score margins. On convergence,
all sufficiently late scores are negative by the margin. On divergence, the
positive margin is exceeded infinitely often. Only summability of thin strips
and an eventual pathwise comparison are assumed in addition to the event test. -/
theorem score_margin_transfer (G X : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    (hstrip : Summable (fun i => μ.real {x | |G i x| ≤ 4 * b i}))
    (hclose : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, |X i x - G i x| ≤ b i)
    (htest : ∀ᵐ x ∂μ, (∃ᶠ i in atTop, 0 < G i x) ↔
        ¬ Summable (fun i => μ.real {x | 0 < G i x})) :
    ∀ᵐ x ∂μ,
      (Summable (fun i => μ.real {y | 0 < G i y}) → ∀ᶠ i in atTop, X i x < -2*b i) ∧
      (¬ Summable (fun i => μ.real {y | 0 < G i y}) → ∃ᶠ i in atTop, 2*b i < X i x) := by
  have hne := hstrip.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hne
  filter_upwards [ae_eventually_notMem hne, hclose, htest] with x hx hc ht
  constructor
  · intro hs
    have hneg : ∀ᶠ i in atTop, ¬0 < G i x := by
      by_contra h
      exact ht.mp h hs
    filter_upwards [hx, hc, hneg] with i hi hi' hn
    change ¬ |G i x| ≤ 4 * b i at hi
    rw [abs_of_nonpos (le_of_not_gt hn)] at hi
    linarith [(abs_le.mp hi').2, (abs_nonneg _).trans hi']
  · intro hs
    apply (ht.mpr hs).mp
    filter_upwards [hx, hc] with i hi hi' hp
    change ¬ |G i x| ≤ 4 * b i at hi
    rw [abs_of_pos hp] at hi
    linarith [(abs_le.mp hi').1, (abs_nonneg _).trans hi']

end Irregular
