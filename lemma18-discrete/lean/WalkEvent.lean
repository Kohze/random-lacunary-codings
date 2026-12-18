import WalkAssumptions
import ScaleBarrier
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
  {w : ℝ → ℝ} {Z : ℕ → Ω → ℝ} {τ N r₁ r₂ R : ℝ}

/-- The event for the unnormalised partial sums is exactly survival for
the standardised walk between the two rounded exponential times. -/
theorem walk_event_mass (W : StandardWalk P Z R) (hτ : 0 < τ) (hN : 1 < N) (e : ℕ → ℝ) :
    (P.map (fun ω j => τ * ∑ i ∈ Finset.range j, Z i ω)).real (avoidBoundary w τ N r₁ r₂ e) =
      massAt P Z (fun j => ouBarrier w (log j) + e j)
        ⌈exp (log N * r₁)⌉₊ ⌊exp (log N * r₂)⌋₊ := by
  have hm : Measurable (fun ω j => τ * ∑ i ∈ Finset.range j, Z i ω) :=
    Measurable.of_eval fun j => (measurable_const (a := τ)).mul
      (Finset.measurable_fun_sum (Finset.range j) fun i _ => W.meas i)
  rw [map_measureReal_apply hm (avoidBoundary_measurable _ _ _ _ _ _), massAt]
  congr 1
  ext ω
  simp only [Set.mem_preimage,avoidBoundary,surviving,mem_ofPred_eq,Finset.mem_Icc,
    Nat.ceil_le, Nat.le_floor_iff (exp_pos _).le, and_imp, rpow_def_of_pos (zero_lt_one.trans hN)]
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  have hj0 : 0 < (j:ℝ) := (exp_pos _).trans_le hj
  rw [walkState, div_le_iff₀ (sqrt_pos_of_pos hj0), walkBoundary, sqrt_mul hj0.le]
  unfold ouBarrier
  rw [show τ * (√(j:ℝ) * √(2*log (log j) + log (log (log j)) -
        2*log (w (log (log j))) + ouConstant)) + τ * √(j:ℝ) * e j =
      τ * ((√(2*log (log j) + log (log (log j)) -
        2*log (w (log (log j))) + ouConstant) + e j) * √(j:ℝ)) by ring]
  exact mul_le_mul_iff_right₀ hτ

theorem windowIntegral_eq (w : ℝ → ℝ) (hN : 1 < N) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    windowIntegral w N r₁ r₂ =
      (∫ v in log (log N * r₁)..log (log N * r₂), w v) / log 2 := by
  rw [windowIntegral, log_mul (log_pos hN).ne' h₁.ne', log_mul (log_pos hN).ne' h₂.ne']

end Lacunary
