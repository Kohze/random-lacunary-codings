import ClockDrift

open Real Finset
noncomputable section
namespace Irregular

/-- Positive completed block lengths give the linear block-count hypothesis
    directly by the dyadic band estimate. No spacing assumptions on indices. -/
theorem DyadicProfile.card_bound {P : Calendar} {l : ℕ} {n : ℕ → ℝ} {r : ℝ}
    (hp : DyadicProfile P l n r) (hr : 0 ≤ r) (hr' : r < 1)
    (hn : ∀ k ∈ P.test.K, 1 ≤ n k) :
    (P.test.K.card:ℝ)+1 ≤ (2/(1-r) * √2 + 1) * ((l:ℝ)+1) := by
  have hk := capped_profile_bound P.test.K n l (show (0:ℝ) < 2 by norm_num)
    hr hr' hp.sep hp.upper
  have h : (P.test.K.card:ℝ) ≤ ∑ k ∈ P.test.K, √(min (n k) 2) := by
    calc
      _ = ∑ _k ∈ P.test.K, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun k h => ?_
        simpa using Real.sqrt_le_sqrt (le_min (hn k h) (by norm_num : (1:ℝ) ≤ 2))
  linarith only [h.trans hk, Nat.cast_nonneg (α := ℝ) l]

end Irregular
