import BoundarySeries
import TargetGap
import GroupGap

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- Gaussian sharpness at the iterated-logarithm scale, for every
    dyadic calendar with at most logarithmic report costs.
    The multiplier A need not be monotone. -/
theorem dyadic_mass_sharpness (q : Resets) (hs : ∀ k, q.s k = 2^k+1)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ k : ℕ, q.g (2^(k+1)+1) ≤ B*((k:ℝ)+1))
    {I τ : ℝ} (hI : 0 < I) (hτ : 0 < τ)
    (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) :
    ∃ (O U : Set ℕ) (K : ℝ), 0 < K ∧
      Tendsto (fun t : ℕ => (observationCount O t : ℝ) / t) atTop (𝓝 (1/2)) ∧
      Tendsto (fun t : ℕ => (observationCount U t : ℝ) / t) atTop (𝓝 (1/2)) ∧
      (∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ) - observationCount U t| ≤
        K * A t * √(t:ℝ) / √(log (log (t:ℝ)))) ∧
      ¬ Summable (maskedMass q O I 0 (I/4) τ) ∧
      Summable (maskedMass q U I 0 (I/4) τ) := by
  obtain ⟨w⟩ := harmonic_groups_exist hA
  let m := targetCount I τ (lowHeight w)
  let n := targetCount I τ (highHeight w)
  have hm : ∀ k, m k ≤ 2^k := target_cap hI hτ (lowHeight_nonneg w)
  have hn : ∀ k, n k ≤ 2^k := target_cap hI hτ (highHeight_nonneg w)
  obtain ⟨C,hC,hgap⟩ := target_gap w hI hτ
  obtain ⟨K,hK,h⟩ := group_gap w hA m n hm hn hC.le hgap
  refine ⟨balancedMask m,balancedMask n,K,hK,
    balanced_density m hm (target_density I τ (lowHeight_nonneg w) (lowHeight_le w)),
    balanced_density n hn (target_density I τ (highHeight_nonneg w) (highHeight_le w)),h,?_,?_⟩
  · exact fun h' => lowHeight_not_summable w
      ((target_series_iff q hs hB hg hI hτ (lowHeight_nonneg w) (lowHeight_le w)).mp h')
  · exact (target_series_iff q hs hB hg hI hτ (highHeight_nonneg w)
      (highHeight_le w)).mpr (highHeight_summable w)

/-- Explicit family showing the timing hypotheses are realizable.
    The cap allows the small resets to obey an arbitrary positive precision budget. -/
def logarithmicResets (δ γ : ℝ) (hd : 0 < δ) (hd' : δ < 1/4) : Resets where
  s := fun k => 2^k+1
  g := fun j => min (Real.log (j:ℝ)) (γ * j)
  δ := δ
  pos := hd
  small := hd'
  first := by norm_num
  mono := fun _ _ h => Nat.add_lt_add_right (pow_lt_pow_right₀ (by norm_num) h) 1

theorem log_reset_growth (δ γ : ℝ) (hd : 0 < δ) (hd' : δ < 1/4) (k : ℕ) :
    (logarithmicResets δ γ hd hd').g (2^(k+1)+1) ≤ 2*((k:ℝ)+1) := by
  apply min_le_of_left_le
  push_cast
  have hp : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  have hh : (2:ℝ)^(k+1)+1 ≤ 2^(k+2) := by rw [pow_succ 2 (k+1)]; linarith
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_pow]
  push_cast
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Irregular
