import SpikeGeometry

open Real Finset Filter
noncomputable section
namespace Irregular

theorem band_bounds {K : ℝ} (hK : 1 ≤ K) {t n : ℕ} (h : t ∈ lateBand K n) :
    0 < t ∧ t ≤ n ∧ (n:ℝ) ≤ K*t ∧
    log (n:ℝ) - log K ≤ log (t:ℝ) ∧ log (t:ℝ) ≤ log (n:ℝ)-log K + log K := by
  obtain ⟨ht,hu⟩ := mem_filter.mp h
  have ⟨ha,hb⟩ := mem_Icc.mp ht
  have hc : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ha)
  refine ⟨ha,hb,hu,?_,?_⟩
  · rw [sub_le_iff_le_add,add_comm,← Real.log_mul (zero_lt_one.trans_le hK).ne' hc.ne']
    exact Real.log_le_log (hc.trans_le (by exact_mod_cast hb)) hu
  rw [sub_add_cancel]
  exact Real.log_le_log hc (by exact_mod_cast hb)

def lateCost (K : ℝ) (N : ℕ → ℕ) (I σ θ d : ℝ) (s n : ℕ) :=
  gaussianCells (lateBand K n) (fun t => clockBarrier I σ θ (d*s) t (N t))
    (fun t => log (t:ℝ))

/-- A triangular spike forces a single-tail criterion. All other dates,
    including the edges of the spike, are covered by the upper bound. -/
theorem spike_block_cost {K : ℝ} (hK : 3 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (s n p : ℕ) (r z τ : ℝ),
      SpikeGeometry s n p r → 0 < τ → 2 ≤ z → z ≤ 2*r →
      (∀ t ∈ lateBand K n, N t = spikeCount p (spikeWidth (4*τ) τ τ s p z) t) →
      normalTail z ≤ C*lateCost K N (4*τ) τ (1/2) τ s n ∧
      lateCost K N (4*τ) τ (1/2) τ s n ≤ C*normalTail z := by
  have hk : 1 ≤ K := by linarith
  obtain ⟨C,hC,h⟩ := spike_cost (Real.log_nonneg hk)
  refine ⟨C,hC,?_⟩
  intro N s n p r z τ g hτ hz hu hn
  obtain ⟨hp,hs,_,_⟩ := spike_sizes g
  let w := spikeWidth (4*τ) τ τ s p z
  obtain ⟨hw,hw',_,hpn,_,_⟩ := spike_width_bounds g hτ hz hu
  have hI : 0 < 4*τ := by positivity
  have hp' : p ∈ lateBand K n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hpn⟩,
    g.left.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))⟩
  have hsize : 2*τ*z ≤ (4*τ)*√(p:ℝ) := by
    have h' := mul_le_mul_of_nonneg_left (by linarith [g.rate] : 2*z ≤ 4*√(p:ℝ)) hτ.le
    linarith
  obtain ⟨b,l,hl,hl',hlog⟩ := spike_log_band g hz hu
  let U := (lateBand K n).filter fun t : ℕ => |(t:ℝ)-p| ≤ 2*w
  refine h _ U p _ _ z (log (n:ℝ)-log K) b l hp' hz ?_ hl hl' ?_ ?_ ?_
  · rw [hn p hp']
    exact (spike_barrier_center hI hτ hp hw rfl).trans (spike_rounding g hτ hz hu)
  · exact fun t ht => (band_bounds hk ht).2.2.2
  · intro t ht
    obtain ⟨ht',hd⟩ := mem_filter.mp ht
    refine ⟨?_,hlog t (hd.trans hw')⟩
    rw [hn t ht']
    exact spike_barrier_inside hI hτ hp (band_bounds hk ht').1 (by linarith) hsize rfl hd
  intro t ht ho
  obtain ⟨ht',htn,_⟩ := band_bounds hk ht
  have hd : 2*w ≤ |(t:ℝ)-p| := le_of_not_ge (fun hh => ho (mem_filter.mpr ⟨ht,hh⟩))
  rw [hn t ht]
  apply le_trans _ (spike_barrier_outside hI hτ ht' hd)
  rw [le_div_iff₀ (by positivity)]
  have ha : 2*z*√(t:ℝ) ≤ 8*r*√(n:ℝ) := by
    have h₁ : 2*z ≤ 8*r := by linarith [g.rate]
    exact mul_le_mul h₁ (Real.sqrt_le_sqrt (by exact_mod_cast htn))
      (sqrt_nonneg _) (by linarith [g.rate])
  exact (show 2*z*(τ*√(t:ℝ)) = τ*(2*z*√(t:ℝ)) by ring).le.trans
    (mul_le_mul_of_nonneg_left (ha.trans g.lower) hτ.le)

end Irregular
