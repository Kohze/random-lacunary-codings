import WindowBounds
import IntegralEpochs
import ResidueEpochs

open MeasureTheory ProbabilityTheory Set Real Filter Finset
noncomputable section
namespace Lacunary

/-- A quadrature grid in the L variable. Samples y may differ from
cell endpoints, which allows the integer rounding of the test horizons. -/
structure PrecisionGrid (B : ℝ → ℝ) (a : ℝ) where
  m : ℕ → ℕ
  t : ℕ → ℕ → ℝ
  y : ℕ → ℕ → ℝ
  h : ℝ
  c : ℝ
  C : ℝ
  K : ℝ
  ha : 1 < a
  hh : 0 < h
  hc : 0 < c
  start : ∀ i : ℕ, t i 0 = a + i*h
  finish : ∀ i : ℕ, t i (m i) = a + (i+1 : ℝ)*h
  step : ∀ i j, j < m i → t i j < t i (j+1)
  cell : ∀ i j, j < m i → ∀ x ∈ Ioc (t i j) (t i (j+1)),
    c ≤ (t i (j+1)-t i j)*log x ∧ (t i (j+1)-t i j)*log x ≤ C ∧
    |B x - B (y i j)| ≤ K

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {B : ℝ → ℝ} {a : ℝ}

/-- The convergent branch of the probabilistic window argument. F is
the absence of a sufficiently high excursion in the specified window. -/
theorem precision_convergence (G : PrecisionGrid B a) (hB : ContinuousOn B (Ici a))
    (F : ℕ → ℕ → Set Ω) (Q : ℕ → ℕ → ℝ) (K : ℝ)
    (hF : ∀ i j, j < G.m i → μ.real (F i j) * exp (Q i j) ≤ 2)
    (hQ : ∀ i j, j < G.m i → B (G.y i j) - K ≤ Q i j)
    (h : IntegrableOn (rate B) (Ioi a)) :
    ∀ᵐ x ∂μ, ∀ᶠ i in atTop, ∀ j < G.m i, x ∉ F i j := by
  apply eventually_all_windows μ G.m F (fun i j => B (G.y i j)) Q K hF hQ
  exact (epoch_grid_iff G.ha G.hh G.hc hB G.m G.t G.y G.start G.finish G.step G.cell).mp h

/-- Inputs for the divergent branch. S is a full-walk survival event at a
lower barrier. U is survival on the union of two windows at the unshifted
barrier. E includes the endpoint and information restrictions. -/
structure RecoveryWindows (G : PrecisionGrid B a) where
  S : ℕ → ℕ → Set Ω
  U : ℕ → ℕ → ℕ → Set Ω
  E : ℕ → ℕ → Set Ω
  Q : ℕ → ℕ → ℝ
  R : ℕ → ℕ → ℕ → ℝ
  K : ℝ
  c : ℝ
  κ : ℝ
  hc : 0 < c
  hk : 0 < κ
  meas : ∀ i j, j < G.m i → MeasurableSet (E i j)
  endpoint : ∀ i j, j < G.m i → κ * μ.real (S i j) ≤ μ.real (E i j)
  cover : ∀ i j k, j ≤ k → k < G.m i → E i j ∩ E i k ⊆ U i j k
  single : ∀ i j, j < G.m i → 1/2 ≤ μ.real (S i j) * exp (Q i j)
  pair : ∀ i j k, j ≤ k → k < G.m i → μ.real (U i j k) * exp (R i j k) ≤ 2
  shift : ∀ i j, j < G.m i → Q i j ≤ B (G.y i j) + K
  gap : ∀ i j k, j ≤ k → k < G.m i →
      B (G.y i j) - K + c*((k-j : ℕ) : ℝ) ≤ R i j k

/-- Integral divergence gives infinitely many joint successes. In particular
the single-window estimates need not supply a divergent subseries in advance. -/
theorem precision_divergence (G : PrecisionGrid B a) (hB : ContinuousOn B (Ici a))
    (W : RecoveryWindows μ G)
    (hi : ∀ r : Fin 16, iIndepSet (fun i => epoch G.m W.E (i*16 + r.val)) μ)
    (h : ¬ IntegrableOn (rate B) (Ioi a)) :
    ∀ᵐ x ∂μ, ∃ᶠ i in atTop, ∃ j < G.m i, x ∈ W.E i j := by
  let d := W.κ * ((1/2) * exp (-W.K))
  have hd : 0 < d := mul_pos W.hk (by positivity)
  let w (i j : ℕ) := d * exp (-B (G.y i j))
  have hl (i j : ℕ) (hj : j < G.m i) : w i j ≤ μ.real (W.E i j) := by
    refine le_trans ?_ (W.endpoint i j hj)
    unfold w d
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (survival_lower (W.single i j hj) (W.shift i j hj)) W.hk.le
  let A := (2 * exp W.K) / d
  have hA : 0 < A := by unfold A; positivity
  have hr : exp (-W.c) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr W.hc)
  have hp (i j k : ℕ) (hs : j ≤ k) (hk : k < G.m i) :
      μ.real (W.E i j ∩ W.E i k) ≤ A * w i j * exp (-W.c) ^ (k-j) := by
    refine (measureReal_mono (W.cover i j k hs hk)).trans ?_
    have he := overlap_upper (W.pair i j k hs hk) (W.gap i j k hs hk)
    unfold w A
    rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
    exact he
  refine infinitely_many_residue_epochs μ G.m W.E w (m := 16) (by decide)
    hA (exp_pos _).le hr W.meas (fun _ _ _ => mul_nonneg hd.le (exp_pos _).le) hl hp hi ?_
  intro hw
  apply h
  apply (epoch_grid_iff G.ha G.hh G.hc hB G.m G.t G.y G.start G.finish G.step G.cell).mpr
  have he := hw.mul_left d⁻¹
  simpa only [w, ← mul_sum, inv_mul_cancel_left₀ hd.ne'] using he

end Lacunary
