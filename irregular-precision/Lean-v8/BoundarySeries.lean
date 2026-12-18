import EndpointTest
import BlockSup

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- Endpoint test on dyadic blocks. In the convergent case a quadratic
    cost in the block number is enough. No eventual vanishing of individual
    profits is needed since the strict positive margin grows exponentially. -/
theorem dyadic_endpoint_test (q : Resets) (hs : ∀ k, q.s k = 2^k+1)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ k : ℕ, q.g (2^(k+1)+1) ≤ B*((k:ℝ)+1))
    (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {I τ : ℝ} (hI : 0 < I) (hτ : 0 < τ)
    (h : ∀ᶠ k : ℕ in atTop, 3/8 ≤ (m k : ℝ)/(2:ℝ)^k) :
    Summable (maskedMass q (balancedMask m) I 0 (I/4) τ) ↔
      Summable fun k => canonicalWalk.real {x | 0 < terminalScore m I τ k x} := by
  constructor
  · intro hu
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (dyadic_mass_lower q hs m hm I τ) (hu.comp_injective (endpointIndex_injective q hs))
  intro hu
  have ht := hu.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  have he : ∀ᵐ x ∂canonicalWalk, ∀ᶠ k : ℕ in atTop, terminalScore m I τ k x ≤ 0 := by
    filter_upwards [ae_eventually_notMem ht] with x hx
    exact hx.mono fun _ hk => le_of_not_gt hk
  obtain ⟨x,⟨C,hC,hx⟩,hy⟩ := ((block_sup_bound m hm hI τ h he).and
    (masked_gaussian_alternative q (balancedMask m) I 0 (I/4) hτ)).exists
  by_contra hn
  obtain ⟨u,hp,hb⟩ := ((hy.2 hn).and_eventually
    (dyadic_buffer hs (add_nonneg hB hC.le))).exists
  exact (not_lt_of_ge ((dyadic_value_upper q hs hB hC hg m I τ x hx u).trans hb))
    ((selection_iff _ _ _).mp hp)

theorem target_series_iff (q : Resets) (hs : ∀ k, q.s k = 2^k+1)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ k : ℕ, q.g (2^(k+1)+1) ≤ B*((k:ℝ)+1))
    {I τ : ℝ} (hI : 0 < I) (hτ : 0 < τ) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hb : ∀ i, z i ≤ 2*√(log (i:ℝ))) :
    Summable (maskedMass q (balancedMask (targetCount I τ z)) I 0 (I/4) τ) ↔
      Summable (fun i => normalTail (z i)) := by
  have ht := (target_density I τ hz hb).eventually (le_mem_nhds
    (by norm_num : (3:ℝ)/8 < 1/2))
  exact (dyadic_endpoint_test q hs hB hg _ (target_cap hI hτ hz) hI hτ ht).trans
    (target_tail_iff hI hτ hz hb)

end Irregular
