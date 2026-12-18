import StreamConcrete
import WindowSchedule
import StreamAlternative

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

def walkSample (p : WindowSchedule) (X : ℕ → Ω → ℝ) (N : ℕ → ℕ)
    (I a τ : ℝ) (D : ℕ → ℝ) (i : ℕ) (ω : Ω) :=
  walkTrace (p.P i) N I a τ D (fun k => X k ω)

def walkProbability (μ : Measure Ω) (p : WindowSchedule) (X : ℕ → Ω → ℝ)
    (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ) (i : ℕ) :=
  μ.real {ω | 0 < value (p.P i).test (walkSample p X N I a τ D i ω)}

theorem walk_probability_eq (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (p : WindowSchedule) (N : ℕ → ℕ) (I a τ : ℝ) (D : ℕ → ℝ) (i : ℕ) :
    walkProbability μ p X N I a τ D i =
      scoreProb (walkMeasure μ X (p.t i) (width p i)) (p.P i).test
        (walkTrace (p.P i) N I a τ D) (scale p τ i) :=
  walk_marginal_law hm hi hl (p.P i) N I a τ D (p.t i) (width p i)
    (width_bounds p i).1 (width_bounds p i).2 (prior_gap p i) (p.first i)
    (Set.Ioi 0) measurableSet_Ioi

/-- The dyadic Gaussian score test of Theorem 8. The series uses the true
    event probabilities for the two independent walks. No joint score law,
    variance inequality, lag estimate or marginal estimate is assumed. -/
theorem walk_alternative (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (p : WindowSchedule) (N : ℕ → ℕ) (hN : ∀ t, N t ≤ t)
    (I a : ℝ) {τ : ℝ} (hτ : 0 < τ) (D : ℕ → ℝ) (Z : ℕ → Ω → Trace)
    (hclose : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, Near (p.P i).test (Z i ω)
      (walkSample p X N I a τ D i ω) (buffer p i)) :
    ∀ᵐ ω ∂μ,
      ((Summable (walkProbability μ p X N I a τ D)) →
        ∀ᶠ i in atTop, Negative (p.P i).test (Z i ω) (2 * buffer p i)) ∧
      ((¬ Summable (walkProbability μ p X N I a τ D)) →
        ∃ᶠ i in atTop, Selected (p.P i).test (Z i ω) (2 * buffer p i)) := by
  let ν := fun i => walkMeasure μ X (p.t i) (width p i)
  let hp : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => walkMeasure_prob μ hm (p.t i) (width p i)
  let U := fun i => walkTrace (p.P i) N I a τ D
  have heq : walkProbability μ p X N I a τ D =
      fun i => scoreProb (ν i) (p.P i).test (U i) (scale p τ i) :=
    funext (walk_probability_eq hm hi hl p N I a τ D)
  rw [heq]
  have hs (i : ℕ) : 0 < scale p τ i := by
    have hw := (width_bounds p i).1
    unfold scale
    positivity
  refine stream_alternative (W := ℕ → ℝ) μ ν p.P N I a τ Z (walkSample p X N I a τ D)
    U (buffer p) (scale p τ) (fun i => by unfold buffer; positivity)
    hs (schedule_margins p hτ) (schedule_separated p)
    (fun i => measurable_walk_value (p.P i) N I a τ D) ?_ hclose ?_
    p.epoch p.geom.bound p.n p.hr p.hr' (scaleFloor_pos p hτ) hN (schedule_prior p)
    (fun j => (p.profile j).sep) ?_ (scale_lower p hτ) ?_
  · intro i
    exact walk_marginal_law hm hi hl (p.P i) N I a τ D (p.t i) (width p i)
      (width_bounds p i).1 (width_bounds p i).2 (prior_gap p i) (p.first i)
  · intro i
    exact measurableSet_lt measurable_const
      ((measurable_walk_value (p.P i) N I a τ D).comp (Measurable.of_eval hm))
  · intro j k hk
    rw [pow_succ']
    exact (p.profile j).upper k hk
  · intro i j hij
    exact walkPair hm hi hl (p.P i) (p.P j) N I a τ D (2^(p.epoch i+1))
      (p.t j) (width p j) (width_bounds p j).1 (width_bounds p j).2
      (p.geom.fresh_after j hij) hN
      (fun _ ht => Nat.le_of_lt_succ (mem_range.mp ((p.profile i).dates_subset ht)))
      (prior_gap p j) (p.first j)

end Irregular
