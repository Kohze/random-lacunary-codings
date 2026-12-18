import ResetSchedule
import JointSeries

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

open scoped Classical in
def observationCount (O : Set ℕ) (t : ℕ) :=
  ((Icc 1 t).filter fun j => j ∈ O).card

theorem observationCount_le (O : Set ℕ) (t : ℕ) : observationCount O t ≤ t := by
  classical
  unfold observationCount
  exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

/-- Gaussian summands on the entire countable set of nonempty
    (epoch, block) pairs, with no arbitrary enumeration. -/
def resetProbability (μ : Measure Ω) (X : ℕ → Ω → ℝ) (q : Resets)
    (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ) (u : Eligible q) :=
  μ.real {ω | 0 < value (exactCalendar q u).test
    (walkTrace (exactCalendar q u) N I a τ D (fun k => X k ω))}

theorem reset_series_stability (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (N M : ℕ → ℕ) {I a τ K : ℝ}
    (hI : 0 ≤ I) (ha : 0 ≤ a) (hτ : 0 < τ) (D : ℕ → ℝ) (hK : 0 ≤ K)
    (hclock : ∀ᶠ t : ℕ in atTop,
      |(N t : ℝ) - M t| ≤ K * √(t:ℝ) / √(log (log (t:ℝ)))) :
    Summable (resetProbability μ X q N I a τ D) ↔
      Summable (resetProbability μ X q M I a τ D) := by
  have h := lateTests_cofinite q
  rcases (lateTests q).finite_or_infinite with hf|hf
  · let _ := finite_of_finite_compl h hf
    exact iff_of_true Summable.of_finite Summable.of_finite
  obtain ⟨e⟩ := nonempty_nat_equiv hf
  rw [summable_cofinite_index h e, summable_cofinite_index h e
      (resetProbability μ X q M I a τ D)]
  exact walk_series_stability hm hi hl (resetSchedule q e) N M hI ha hτ D hK hclock

def resetBuffer (q : Resets) (u : Eligible q) : ℝ :=
  (2:ℝ) ^ ((u.val.1 : ℝ)*(9/20))

/-- Conditional transfer of both margin conclusions from the Gaussian
    series on all eligible windows. This also covers finite families. -/
theorem reset_alternative (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (N : ℕ → ℕ) (hN : ∀ t, N t ≤ t)
    (I a : ℝ) {τ : ℝ} (hτ : 0 < τ) (D : ℕ → ℝ) (F S : Ω → ℕ → ℝ)
    (hc : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      ∀ t : ℕ, t ≤ 2^(l+1) →
        |F ω t - observed N I a (streamWalk 0 (fun k => X k ω)) t| ≤
          C * (2:ℝ)^((l:ℝ)*(11/25)) ∧
        |S ω t - (D t + τ * streamWalk 1 (fun k => X k ω) t)| ≤
          C * (2:ℝ)^((l:ℝ)*(11/25))) :
    ∀ᵐ ω ∂μ,
      (Summable (resetProbability μ X q N I a τ D) →
        ∀ᶠ u in cofinite, Negative (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2 * resetBuffer q u)) ∧
      (¬ Summable (resetProbability μ X q N I a τ D) →
        ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2 * resetBuffer q u)) := by
  have h := lateTests_cofinite q
  rcases (lateTests q).finite_or_infinite with hf|hf
  · let _ := finite_of_finite_compl h hf
    refine ae_of_all _ fun _ => ⟨fun _ => eventually_cofinite.mpr (Set.toFinite _),
      fun h' => (h' Summable.of_finite).elim⟩
  obtain ⟨e⟩ := nonempty_nat_equiv hf
  let p := resetSchedule q e
  have he := tendsto_epoch_atTop p.geom.bound
  have H := cumulative_alternative hm hi hl p N hN I a hτ D F S (by
    filter_upwards [hc] with ω hw
    obtain ⟨C,hC,hc'⟩ := hw
    exact ⟨C,hC,he.eventually hc'⟩)
  filter_upwards [H] with ω hw
  rw [summable_cofinite_index h e, eventually_cofinite_index h e, frequently_cofinite_index h e]
  exact hw

end Irregular
