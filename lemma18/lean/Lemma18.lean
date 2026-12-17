import RelativeRate
open Real MeasureTheory Set Filter
noncomputable section
namespace Lacunary

/-- The nonstandardized barrier and integral exactly in the variables
of §9.1. The probability measure below is the law of the whole walk V. -/
def walkBoundary (w : ℝ → ℝ) (τ : ℝ) (j : ℕ) :=
  τ * √((j:ℝ) * (2*log (log j) + log (log (log j)) -
    2*log (w (log (log j))) + ouConstant))

def avoidBoundary (w : ℝ → ℝ) (τ N r₁ r₂ : ℝ) (e : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {V | ∀ j : ℕ, N^r₁ ≤ (j:ℝ) → (j:ℝ) ≤ N^r₂ →
    V j ≤ walkBoundary w τ j + τ * √(j:ℝ) * e j}

def windowIntegral (w : ℝ → ℝ) (N r₁ r₂ : ℝ) :=
  (∫ v in (log (log N) + log r₁)..(log (log N) + log r₂), w v) / log 2

def windowRate (C N : ℝ) := C * (log (log (log N)) / √(log (log N)))

theorem avoidBoundary_measurable (w : ℝ → ℝ) (τ N r₁ r₂ : ℝ) (e : ℕ → ℝ) :
    MeasurableSet (avoidBoundary w τ N r₁ r₂ e) := by
  have eq : avoidBoundary w τ N r₁ r₂ e =
      ⋂ j : ℕ, ⋂ _ : N^r₁ ≤ (j:ℝ), ⋂ _ : (j:ℝ) ≤ N^r₂,
        {V : ℕ → ℝ | V j ≤ walkBoundary w τ j + τ * √(j:ℝ) * e j} := by
    ext V
    simp [avoidBoundary]
  rw [eq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {w : ℝ → ℝ} {ν : Measure (ℕ → ℝ)} {τ N r₁ r₂ K C : ℝ}

/-- The missing realization is an explicit hypothesis, including
the law of the whole walk, before any perturbation is selected. -/
structure WindowRealization (P : Measure Ω) (ν : Measure (ℕ → ℝ))
    (w : ℝ → ℝ) (τ N r₁ r₂ K C : ℝ) where
  T : WalkTest P w
  left : T.G.a = log N * r₁
  right : T.G.b = log N * r₂
  size : T.G.κ = K / log (log N)
  measurable : Measurable (fun ω j => τ * T.J.W j ω)
  law : P.map (fun ω j => τ * T.J.W j ω) = ν
  y : ℝ
  budget : WalkRate T y (windowRate C N)

theorem windowRate_zero (C : ℝ) : Tendsto (windowRate C) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  have ht := (h.comp (tendsto_log_atTop.comp tendsto_log_atTop)).const_mul C
  unfold windowRate
  simpa only [Function.comp_def, sqrt_eq_rpow,mul_zero] using ht

theorem walk_transfer (R : WindowRealization P ν w τ N r₁ r₂ K C)
    (hτ : 0 < τ) (hN : 1 < N) (e : ℕ → ℝ) :
    ν.real (avoidBoundary w τ N r₁ r₂ e) = P.real (R.T.event e) := by
  refine Eq.trans (congrArg (fun m : Measure (ℕ → ℝ) => m.real (avoidBoundary w τ N r₁ r₂ e)) R.law.symm) ?_
  rw [map_measureReal_apply R.measurable (avoidBoundary_measurable _ _ _ _ _ _)]
  congr 1
  ext ω
  simp only [Set.mem_preimage,avoidBoundary,WalkTest.event,mem_ofPred_eq,R.left,R.right,
    rpow_def_of_pos (zero_lt_one.trans hN)]
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  have hj0 : 0 < (j:ℝ) := (exp_pos _).trans_le hj
  rw [div_le_iff₀ (sqrt_pos_of_pos hj0),walkBoundary,sqrt_mul hj0.le]
  unfold ouBarrier
  rw [show τ * (√(j:ℝ) * √(2*log (log j) + log (log (log j)) -
        2*log (w (log (log j))) + ouConstant)) + τ * √(j:ℝ) * e j =
      τ * ((√(2*log (log j) + log (log (log j)) -
        2*log (w (log (log j))) + ouConstant) + e j) * √(j:ℝ)) by ring]
  exact mul_le_mul_iff_right₀ hτ

theorem walk_window_estimate [IsProbabilityMeasure P]
    (R : WindowRealization P ν w τ N r₁ r₂ K C)
    (hτ : 0 < τ) (hN : 1 < N) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (e : ℕ → ℝ) (he : ∀ j, |e j| ≤ K/log (log N)) :
    |ν.real (avoidBoundary w τ N r₁ r₂ e) / exp (-windowIntegral w N r₁ r₂) - 1|
      ≤ 8*windowRate C N := by
  have heq : R.T.Q = windowIntegral w N r₁ r₂ := by
    unfold WalkTest.Q movingHazard windowIntegral
    rw [R.left,R.right,log_mul (log_pos hN).ne' h₁.ne',log_mul (log_pos hN).ne' h₂.ne']
  rw [walk_transfer R hτ hN e,← heq]
  exact moving_boundary_rate R.budget e (fun j _ => R.size.symm ▸ he j)

/-- Conditional Lemma 18 with the quantifiers in manuscript order.
The realization may depend on the endpoints but not the perturbations. -/
theorem lemma18_conditional [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (h : ∀ᶠ N in atTop, ∀ r₁ r₂ : ℝ, c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 →
      Nonempty (WindowRealization P ν w τ N r₁ r₂ K C)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ∀ r₁ r₂ : ℝ, c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 →
      ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ K/log (log N)) →
      |ν.real (avoidBoundary w τ N r₁ r₂ e) / exp (-windowIntegral w N r₁ r₂) - 1| < δ := by
  intro δ hδ
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    (windowRate_zero C).eventually (Iio_mem_nhds (show (0:ℝ) < δ/8 by linarith))]
    with x hx hN hh
  intro a b ha hab hb e he
  obtain ⟨R⟩ := hx a b ha hab hb
  change windowRate C x < δ/8 at hh
  exact lt_of_le_of_lt (walk_window_estimate R hτ hN (hc.trans_le ha)
    (by linarith only [hc,ha,hab]) e he) (by linarith only [hh])

end Lacunary
