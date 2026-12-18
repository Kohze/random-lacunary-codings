import StreamCov
import LagPair

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem epoch_product (i j : ℕ) (h : i ≤ j) :
    ((2^(i+1) : ℕ) : ℝ) * 2^(j-i) = (2:ℝ)^(j+1) := by
  push_cast
  rw [← pow_add, show i + 1 + (j-i) = j+1 by omega]

/-- The Gaussian score alternative for geometrically spaced calendars.
    Joint input consists of a split into old coordinates, residual paths
    and a fresh normal for each separated pair. -/
theorem stream_alternative {Ω V W : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℕ → Measure V)
    [∀ i, IsProbabilityMeasure (ν i)] (P : ℕ → Calendar)
    (N : ℕ → ℕ) (I a τ : ℝ)
    (X Y : ℕ → Ω → Trace) (U : ℕ → V → Trace) (m σ : ℕ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 < σ i)
    (hs : Summable fun i => m i / σ i)
    (hd : ∀ i, separated (P i).test)
    (hU : ∀ i, Measurable fun v => value (P i).test (U i v))
    (law : ∀ (i : ℕ) (A : Set ℝ), MeasurableSet A →
        μ.real {ω | value (P i).test (Y i ω) ∈ A} =
          ((ν i).prod (gaussianReal 0 1)).real
            {p : V × ℝ | value (P i).test (injectFresh (P i).test (U i p.1) (σ i * p.2)) ∈ A})
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, Near (P i).test (X i ω) (Y i ω) (m i))
    (he : ∀ i, MeasurableSet (hits (fun j => (P j).test) Y i))
    (epoch : ℕ → ℕ) {B : ℕ}
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter (fun j => epoch j = k)).card ≤ B)
    (n : ℕ → ℕ → ℕ) {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hc' : 0 < c)
    (hN : ∀ t, N t ≤ t)
    (hn : ∀ j, ∀ k ∈ (P j).test.K, (P j).prev k ≤ n j k ∧
      ∀ t ∈ ((P j).test.W k).times, t ≤ n j k)
    (hsep : ∀ j, ∀ i ∈ (P j).test.K, ∀ k ∈ (P j).test.K,
      i < k → √(n j i : ℝ) ≤ r * √(n j k : ℝ))
    (hub : ∀ j, ∀ k ∈ (P j).test.K, (n j k : ℝ) ≤ 2^(epoch j+1))
    (hσ : ∀ j, c * √((2:ℝ)^(epoch j+1)) ≤ σ j)
    (pair : ∀ i j, epoch i + 2 ≤ epoch j →
      StreamPair μ W (hits (fun k => (P k).test) Y i)
        (fun ω => value (P j).test (Y j ω)) (P j) N I a τ (σ j) (2^(epoch i+1))) :
    ∀ᵐ ω ∂μ,
      ((Summable fun i => scoreProb (ν i) (P i).test (U i) (σ i)) →
        ∀ᶠ i in atTop, Negative (P i).test (X i ω) (2 * m i)) ∧
      ((¬ Summable fun i => scoreProb (ν i) (P i).test (U i) (σ i)) →
        ∃ᶠ i in atTop, Selected (P i).test (X i ω) (2 * m i)) := by
  refine score_alternative μ ν (fun j => (P j).test) X Y U m σ hm hp hs hd hU law hc he
    epoch hB (le_trans zero_le_one (le_max_left 1 (lagCoeff a τ r c)))
    (show 0 ≤ 1 / √2 by positivity) dyadic_factor.2 (lag_from_ordered μ _ epoch _ ?_)
  intro i j hij
  have h := epoch_product (epoch i) (epoch j) (by omega)
  exact (le_abs_self _).trans (stream_covariance (pair i j hij) (n j)
    (epoch j - epoch i) 0 (by positivity) hr hr' hc' hN (hn j) (hsep j)
    (by rw [h]; exact hub j) (by rw [h]; exact hσ j))

end Irregular
