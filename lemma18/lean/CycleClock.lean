import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space

/-! A finite Kolmogorov inequality, proved by stopping the partial sum at
its first threshold crossing, and the resulting uniform cycle clock bound.
The delay and all the maxima may depend on the durations. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Lacunary

variable {Ω : Type*}

private def stoppedSum (X : ℕ → Ω → ℝ) (d : ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | n+1 => stoppedSum X d n + {ω | |stoppedSum X d n ω| < d}.indicator (X n)

private lemma stoppedSum_small (X : ℕ → Ω → ℝ) (d : ℝ) (ω : Ω) (n : ℕ)
    (h : |stoppedSum X d n ω| < d) :
    stoppedSum X d n ω = ∑ i ∈ Finset.range n, X i ω ∧
      ∀ j ≤ n, |∑ i ∈ Finset.range j, X i ω| < d := by
  induction n with
  | zero =>
    simp [stoppedSum] at h ⊢
    exact h
  | succ n ih =>
    rw [stoppedSum, Pi.add_apply] at h
    by_cases hn : ω ∈ {ω | |stoppedSum X d n ω| < d}
    · obtain ⟨eq, hall⟩ := ih hn
      have he : stoppedSum X d (n+1) ω = ∑ i ∈ Finset.range (n+1), X i ω := by
        rw [stoppedSum, Pi.add_apply, indicator_of_mem hn, eq, Finset.sum_range_succ]
      refine ⟨he, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · rw [← he, stoppedSum, Pi.add_apply]
        exact h
      · exact hall j (Nat.le_of_lt_succ hj')
    · rw [indicator_of_notMem hn, add_zero] at h
      exact False.elim (hn h)

private lemma stoppedSum_meas (X : ℕ → Ω → ℝ) (d : ℝ) (n : ℕ)
    (m : MeasurableSpace Ω) (h : ∀ i < n, Measurable[m] (X i)) :
    Measurable[m] (stoppedSum X d n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [stoppedSum]
    exact hm.add ((h n (Nat.lt_succ_self _)).indicator (measurableSet_lt (continuous_abs.measurable.comp hm) measurable_const))

variable [mΩ : MeasurableSpace Ω] (μ : Measure Ω)

private lemma next_indep (X : ℕ → Ω → ℝ) (hx : ∀ n, Measurable (X n))
    (hi : iIndepFun X μ) (n : ℕ) (d : ℝ) :
    IndepFun ({ω | |stoppedSum X d n ω| < d}.indicator (stoppedSum X d n)) (X n) μ := by
  let M (i : ℕ) := (inferInstance : MeasurableSpace ℝ).comap (X i)
  let m := ⨆ i ∈ Iio n, M i
  have hm : Measurable[m] (stoppedSum X d n) := by
    refine stoppedSum_meas X d n m fun i hi' => measurable_iff_comap_le.mpr ?_
    exact le_iSup_of_le i (le_iSup_of_le (show i ∈ Iio n from hi') le_rfl)
  have hle : ∀ i, M i ≤ mΩ := fun i => (hx i).comap_le
  have hind : iIndep M μ := (iIndepFun_iff_iIndep _ _ _).mp hi
  have hd : Disjoint (Iio n) ({n} : Set ℕ) := by simp
  have hpair := indep_iSup_of_disjoint hle hind hd
  have hp : Indep m (M n) μ := by simpa [m] using hpair
  have hf := hm.indicator (measurableSet_lt (continuous_abs.measurable.comp hm) (measurable_const (a := d)))
  apply (Indep_iff _ _ μ).mpr
  exact fun s t hs ht => (Indep_iff _ _ μ).mp hp s t (hf.comap_le s hs) ht

private lemma stoppedSum_moment (X : ℕ → Ω → ℝ) (hx : ∀ n, Measurable (X n))
    (hi : iIndepFun X μ) (hL : ∀ n, MemLp (X n) 2 μ)
    (hz : ∀ n, ∫ ω, X n ω ∂μ = 0) {V : ℝ}
    (hV : ∀ n, (∫ ω, (X n ω)^2 ∂μ) ≤ V) (d : ℝ) (n : ℕ) :
    MemLp (stoppedSum X d n) 2 μ ∧ (∫ ω, (stoppedSum X d n ω)^2 ∂μ) ≤ n * V := by
  induction n with
  | zero =>
    refine ⟨MemLp.zero, ?_⟩
    simp [stoppedSum]
  | succ n ih =>
    let Z := stoppedSum X d n
    let A := {ω | |Z ω| < d}
    have hm : MeasurableSet A := measurableSet_lt
      (continuous_abs.measurable.comp (stoppedSum_meas X d n mΩ (fun i _ => hx i))) measurable_const
    have hl : MemLp (stoppedSum X d (n+1)) 2 μ := by
      rw [stoppedSum]
      exact ih.1.add ((hL n).indicator hm)
    have hZ : MemLp Z 2 μ := ih.1
    have hA := hZ.indicator hm
    have hcross := hA.integrable_mul (hL n)
    have hzero : (∫ ω, (A.indicator Z * X n) ω ∂μ) = 0 := by
      rw [(next_indep μ X hx hi n d).integral_mul_eq_mul_integral
        hA.aestronglyMeasurable (hL n).aestronglyMeasurable, hz, mul_zero]
    refine ⟨hl, ?_⟩
    have hpt : (fun ω => (stoppedSum X d (n+1) ω)^2) ≤
        (fun ω => (Z ω)^2 + 2 * (A.indicator Z * X n) ω + (X n ω)^2) := by
      intro ω
      change (Z ω + A.indicator (X n) ω)^2 ≤ Z ω ^ 2 + 2 * (A.indicator Z ω * X n ω) + (X n ω)^2
      by_cases hb : ω ∈ A
      · rw [indicator_of_mem hb, indicator_of_mem hb]
        exact le_of_eq (by ring)
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
        simpa using sq_nonneg (X n ω)
    have hg : Integrable (fun ω => (Z ω)^2 + 2 * (A.indicator Z * X n) ω) μ :=
      hZ.integrable_sq.add (hcross.const_mul (2 : ℝ))
    refine (integral_mono hl.integrable_sq (hg.add (hL n).integrable_sq) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hg (hL n).integrable_sq,
      integral_add hZ.integrable_sq (hcross.const_mul (2 : ℝ)),
      integral_const_mul, hzero, mul_zero, add_zero, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih.2 (hV n)

variable [IsProbabilityMeasure μ]

/-- Kolmogorov's maximal bound. Increments may have different laws if they
have mean zero and the same upper bound on the second moment. -/
theorem centered_maximal_bound (X : ℕ → Ω → ℝ) (hx : ∀ n, Measurable (X n))
    (hi : iIndepFun X μ) (hL : ∀ n, MemLp (X n) 2 μ)
    (hz : ∀ n, ∫ ω, X n ω ∂μ = 0) {V : ℝ}
    (hV : ∀ n, (∫ ω, (X n ω)^2 ∂μ) ≤ V) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    μ.real {ω | ∃ j ≤ n, d ≤ |∑ i ∈ Finset.range j, X i ω|} ≤ n * V / d^2 := by
  obtain ⟨hl, hu⟩ := stoppedSum_moment μ X hx hi hL hz hV d n
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg _) hl.integrable_sq (d^2)
  refine le_trans (measureReal_mono (s₂ := {ω | d^2 ≤ (stoppedSum X d n ω)^2}) ?_)
    ((le_div_iff₀ (sq_pos_of_pos hd)).mpr ?_)
  · rintro ω ⟨j,hj,hbad⟩
    have hge : d ≤ |stoppedSum X d n ω| :=
      le_of_not_gt fun hlt => not_lt_of_ge hbad ((stoppedSum_small X d ω n hlt).2 j hj)
    exact sq_le_sq.mpr ((abs_of_pos hd).le.trans hge)
  · rw [mul_comm]
    exact h.trans hu

/-- Delay and accumulated cycle durations stay near the deterministic clock.
The bound is simultaneous for the first n+1 starting times. The random delay
need not be independent of any duration or maximum. -/
theorem cycle_clock_bound (U : ℕ → Ω → ℝ) (D : Ω → ℝ) (m V : ℝ)
    (hu : ∀ i, Measurable (U i)) (hi : iIndepFun U μ)
    (hL : ∀ i, MemLp (fun ω => U i ω - m) 2 μ)
    (hz : ∀ i, ∫ ω, U i ω - m ∂μ = 0)
    (hV : ∀ i, (∫ ω, (U i ω - m)^2 ∂μ) ≤ V)
    (hd₀ : ∀ ω, 0 ≤ D ω) (hint : Integrable D μ) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    μ.real {ω | ∃ i ≤ n, 2 * d ≤ |(D ω + ∑ j ∈ Finset.range i, U j ω) - i*m|} ≤
      (∫ ω, D ω ∂μ) / d + n * V / d^2 := by
  let X (i : ℕ) (ω : Ω) := U i ω - m
  have hx : ∀ i, Measurable (X i) := fun i => (hu i).sub measurable_const
  have hix : iIndepFun X μ := hi.comp (fun _ x => x - m) (fun _ => measurable_id.sub measurable_const)
  have hc := centered_maximal_bound μ X hx hix hL hz hV n hd
  have hdly : μ.real {ω | d ≤ D ω} ≤ (∫ ω, D ω ∂μ) / d := by
    rw [le_div_iff₀ hd, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hd₀) hint d
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hdly hc))
  rintro ω ⟨i,hi',hbad⟩
  by_cases hb : d ≤ D ω
  · exact Or.inl hb
  refine Or.inr ⟨i,hi', ?_⟩
  have eq : (D ω + ∑ j ∈ Finset.range i, U j ω) - i*m =
      D ω + ∑ j ∈ Finset.range i, X j ω := by
    simp [X, Finset.sum_sub_distrib, add_sub_assoc]
  rw [eq] at hbad
  have h := hbad.trans (abs_add_le _ _)
  rw [abs_of_nonneg (hd₀ ω)] at h
  linarith

end Lacunary
