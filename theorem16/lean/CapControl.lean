import ConvergenceBranch

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Lacunary

/-- Uniform eventual control at sampled points suffices even without
summable discard probabilities. -/
theorem rare_failures {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (D : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (D i))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∉ D i) :
    Tendsto (fun n => μ (D n)) atTop (𝓝 0) := by
  let T (n : ℕ) := ⋃ i ≥ n, D i
  have ht (n : ℕ) : MeasurableSet (T n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have ha : Antitone T := by
    intro n m hnm ω hw
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨i,hnm.trans hi,hu⟩
  have hz : μ (⋂ n, T n) = 0 := by
    have hh : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, T n := by
      filter_upwards [h] with ω hw
      obtain ⟨N,hN⟩ := eventually_atTop.mp hw
      intro hx
      obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (mem_iInter.mp hx N)
      exact hN i hi hu
    simpa only [ae_iff,not_not, ofPred_mem_eq] using hh
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun i => (ht i).nullMeasurableSet)
    ha ⟨0,measure_ne_top μ _⟩
  rw [hz] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => zero_le) (fun n => measure_mono (fun _ hw => mem_iUnion₂.mpr ⟨n,le_rfl,hw⟩))

/-- The suffix discrepancy of the modified experiment tends to zero
once its deterministic discard estimate and sampled-path budgets hold.
The conditional source law can depend on the fixed environment. -/
theorem suffix_limit_from_cap {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q P : Measure (ℕ → A)) (F : Ω → ℕ → ℝ)
    (hF : ∀ t, Measurable (fun ω => F ω t))
    (S H r slack : ℕ → ℝ) (χ : ℝ)
    (hχ : 0 < χ) (hcount : ∀ᶠ n in atTop, H n ≤ (n:ℝ))
    (hr : Monotone r)
    (hs : ∀ᶠ t in atTop, χ * t - r t ≤ S t)
    (hf : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, |F ω t - χ * ((t:ℝ) - H t)| ≤ r t)
    (hg : ∀ᶠ t in atTop, 3 * r t + slack t ≤ χ * H t)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, eventVariation (Q.map (fun x i => x (n+i))) P ≤
      μ {ω | ∃ t ≥ n, S t - slack t < F ω t - F ω n} + δ n) :
    Tendsto (fun n : ℕ => eventVariation (Q.map (fun x i => x (n+i))) P) atTop (𝓝 0) := by
  let D (n : ℕ) := {ω | ∃ t ≥ n, S t - slack t < F ω t - F ω n}
  have hm (n : ℕ) : MeasurableSet (D n) := by
    unfold D
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((hF t).sub (hF n)))
  have hd : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ D n := by
    filter_upwards [hf] with ω ho
    filter_upwards [marked_likelihood_cap S (F ω) H r slack χ hχ hcount hr hs ho hg] with n hn
    rintro ⟨t,ht,ht'⟩
    exact ht'.not_ge (hn t ht)
  have he := (rare_failures μ D hm hd).add hδ
  rw [zero_add] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) hbound

end Lacunary
