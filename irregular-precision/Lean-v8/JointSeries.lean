import ScheduledWalk
import WalkIncrement
import ScheduleNear

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

/-- The stability implication of Theorem 11 for the actual Gaussian
    crossing series, including all nonempty eligible sets of a schedule. -/
theorem walk_series_stability (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (p : WindowSchedule) (N M : ℕ → ℕ) {I a τ K : ℝ}
    (hI : 0 ≤ I) (ha : 0 ≤ a) (hτ : 0 < τ) (D : ℕ → ℝ) (hK : 0 ≤ K)
    (hclock : ∀ᶠ t : ℕ in atTop,
      |(N t : ℝ) - M t| ≤ K * √(t:ℝ) / √(log (log (t:ℝ)))) :
    Summable (walkProbability μ p X N I a τ D) ↔
      Summable (walkProbability μ p X M I a τ D) := by
  let ν := fun i => walkMeasure μ X (p.t i) (width p i)
  let hp : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => walkMeasure_prob μ hm (p.t i) (width p i)
  let B := fun (_ : ℕ) => streamWalk 0
  let S := fun (_ : ℕ) (x : ℕ → ℝ) t => D t + τ * streamWalk 1 x t
  have heq (L : ℕ → ℕ) : walkProbability μ p X L I a τ D =
      fun i => clockProb (ν i) (p.P i) L I a (scale p τ i) (B i) (S i) :=
    funext (walk_probability_eq hm hi hl p L I a τ D)
  rw [heq N,heq M]
  refine uniform_clock_stability ν p.epoch p.geom.bound p.P N M hI ha hK p.hr p.hr'
    (scaleFloor_pos p hτ) (fun i k => (p.n i k : ℝ)) p.profile
    (fun i k hk => by exact_mod_cast (p.previous i k hk).1) B S (scale p τ)
    (schedule_separated p) ?_ (fun _ => measurable_stream_walk 0)
    (fun _ t => measurable_const.add (measurable_const.mul (measurable_stream_walk 1 t)))
    (fun i => walk_increment_law hm hi hl (p.t i) (width p i)) hclock
  intro i
  refine le_trans ?_ (scale_lower p hτ i)
  exact mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ _)))
    (scaleFloor_pos p hτ).le

/-- Cumulative path approximation suffices for the full margin alternative.
    The almost sure approximation is an input about the original process. -/
theorem cumulative_alternative (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (p : WindowSchedule) (N : ℕ → ℕ) (hN : ∀ t, N t ≤ t)
    (I a : ℝ) {τ : ℝ} (hτ : 0 < τ) (D : ℕ → ℝ) (F S : Ω → ℕ → ℝ)
    (hc : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ t : ℕ, t ≤ 2^(p.epoch i+1) →
        |F ω t - observed N I a (streamWalk 0 (fun k => X k ω)) t| ≤ scheduleError p C i ∧
        |S ω t - (D t + τ * streamWalk 1 (fun k => X k ω) t)| ≤ scheduleError p C i) :
    ∀ᵐ ω ∂μ,
      (Summable (walkProbability μ p X N I a τ D) →
        ∀ᶠ i in atTop, Negative (p.P i).test
          (cumulativeTrace (p.P i) (F ω) (S ω)) (2 * buffer p i)) ∧
      (¬ Summable (walkProbability μ p X N I a τ D) →
        ∃ᶠ i in atTop, Selected (p.P i).test
          (cumulativeTrace (p.P i) (F ω) (S ω)) (2 * buffer p i)) := by
  refine walk_alternative hm hi hl p N hN I a hτ D
    (fun i ω => cumulativeTrace (p.P i) (F ω) (S ω)) ?_
  filter_upwards [hc] with ω h
  obtain ⟨C,hC,h⟩ := h
  exact cumulative_schedule_near p (F ω) (S ω)
    (observed N I a (streamWalk 0 (fun k => X k ω)))
    (fun t => D t + τ * streamWalk 1 (fun k => X k ω) t) hC h

end Irregular
