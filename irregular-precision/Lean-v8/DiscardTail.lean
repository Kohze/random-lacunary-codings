import AllPrefixes

open Filter Real Finset MeasureTheory
open scoped Topology
noncomputable section
namespace Irregular

variable {Ω : Type*}

/-- A margin failure at any prefix of any block from m onward, charged
    against the entire preceding rounded budget. -/
def discarded (q : Resets) (F V : Ω → ℕ → ℝ) (m : ℕ) :=
  {ω | ∃ k : ℕ, m ≤ k ∧ ∃ t ∈ (blockWindow q k).times,
    -(t:ℝ)^(1/3:ℝ) < budget (blockWindow q) (fun j t => F ω t-F ω (q.s j-1))
      (V ω) (fun j => q.g (lastDate q j+1)) k + (F ω t-F ω (q.s k-1)-V ω t)}

theorem discarded_of_smaller (q : Resets) (F V : Ω → ℕ → ℝ) {ω : Ω} {m k t : ℕ} {A : ℝ}
    (hmk : m ≤ k) (ht : t ∈ (blockWindow q k).times)
    (hA : A ≤ budget (blockWindow q) (fun j u => F ω u-F ω (q.s j-1))
      (V ω) (fun j => q.g (lastDate q j+1)) k)
    (hfail : -(t:ℝ)^(1/3:ℝ) < A + (F ω t-F ω (q.s k-1)-V ω t)) :
    ω ∈ discarded q F V m :=
  ⟨k,hmk,t,ht,hfail.trans_le (add_le_add_left hA _)⟩

/-- Resetting the budget to zero at block m only removes nonnegative
    terms, so a failure for the restarted filter is covered as well. -/
theorem discarded_of_tail_budget (q : Resets) (F V : Ω → ℕ → ℝ) {ω : Ω} {m k t : ℕ}
    (hmk : m ≤ k) (ht : t ∈ (blockWindow q k).times)
    (hfail : -(t:ℝ)^(1/3:ℝ) < (∑ j ∈ Ico m k, roundedGain (blockWindow q j)
      (fun u => F ω u-F ω (q.s j-1)) (V ω) (q.g (lastDate q j+1))) +
        (F ω t-F ω (q.s k-1)-V ω t)) : ω ∈ discarded q F V m := by
  refine discarded_of_smaller q F V hmk ht ?_ hfail
  unfold budget
  refine sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2) ?_
  intro j _ _
  unfold roundedGain
  rw [Int.cast_max, Int.cast_zero]
  exact le_max_right _ _

variable [MeasurableSpace Ω]

theorem measurable_discarded (q : Resets) (F V : Ω → ℕ → ℝ)
    (hf : ∀ t, Measurable fun ω => F ω t) (hv : ∀ t, Measurable fun ω => V ω t)
    (m : ℕ) : MeasurableSet (discarded q F V m) := by
  let B := fun k ω => budget (blockWindow q) (fun j u => F ω u-F ω (q.s j-1))
    (V ω) (fun j => q.g (lastDate q j+1)) k
  have hb (k : ℕ) : Measurable (B k) := by
    unfold B budget
    apply Finset.measurable_fun_sum
    intro j _
    have hr : Monotone (fun x : ℝ => ((max (⌈x⌉ : ℤ) 0 : ℤ) : ℝ)) := by
      intro x y h
      exact Int.cast_le.mpr (max_le_max (Int.ceil_mono h) le_rfl)
    apply hr.measurable.comp
    apply measurable_peak
    intro t
    exact ((hf t).sub (hf (q.s j-1))).sub (((hv t).sub measurable_const).max measurable_const)
  have he : discarded q F V m =
      ⋃ k : ℕ, ⋃ _ : m ≤ k, ⋃ t ∈ (blockWindow q k).times,
        {ω | -(t:ℝ)^(1/3:ℝ) < B k ω + (F ω t-F ω (q.s k-1)-V ω t)} := by
    ext ω
    simp [discarded,B]
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const ((hb k).add (((hf t).sub (hf (q.s k-1))).sub (hv t)))

/-- Eventual safety makes the decreasing intersection null. Continuity
    from above then controls the probability of any future failure. -/
theorem discard_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Resets)
    (F V : Ω → ℕ → ℝ) (hf : ∀ t, Measurable fun ω => F ω t)
    (hv : ∀ t, Measurable fun ω => V ω t)
    (hs : ∀ᵐ ω ∂μ, safePrefixes q (F ω) (V ω)) :
    Tendsto (fun m => μ.real (discarded q F V m)) atTop (𝓝 0) := by
  have hd : Antitone (discarded q F V) := by
    rintro m n h ω ⟨k,hk,ht⟩
    exact ⟨k,h.trans hk,ht⟩
  have hz : μ (⋂ m, discarded q F V m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with ω hω
    obtain ⟨n,hn⟩ := eventually_atTop.mp hω
    intro h
    obtain ⟨k,hk,t,ht,hfail⟩ := Set.mem_iInter.mp h n
    exact hfail.not_ge (hn k hk t ht)
  have hu := tendsto_measure_iInter_atTop (μ := μ)
    (fun m => (measurable_discarded q F V hf hv m).nullMeasurableSet)
    hd ⟨0,measure_ne_top _ _⟩
  rw [hz] at hu
  simpa only [Function.comp_def,ENNReal.toReal_zero,Measure.real] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu

end Irregular
