import BalancedDensity

open MeasureTheory Filter Finset
noncomputable section
namespace Irregular

/-- The whole dyadic block, including short prefixes. -/
def blockSup (m : ℕ → ℕ) (I τ : ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  peak (⟨Icc (2^k+1) (2^(k+1)), by
    have hp : 0 < (2:ℕ)^k := by positivity
    exact ⟨2^k+1, mem_Icc.mpr ⟨le_rfl, by rw [pow_succ]; omega⟩⟩⟩ : Window)
    (fun t => I*blockCount m (k+1) t - I/4*(t:ℝ) - τ*streamWalk 1 x t)

/-- Eventual nonpositivity of the endpoint scores bounds every prefix
    score by a path-dependent multiple of the block index plus one.
    Finitely many exceptional blocks are included by taking a maximum. -/
theorem block_sup_bound (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {I : ℝ} (hI : 0 < I) (τ : ℝ) (h : ∀ᶠ k : ℕ in atTop, 3/8 ≤ (m k : ℝ)/(2:ℝ)^k)
    (he : ∀ᵐ x ∂canonicalWalk, ∀ᶠ k : ℕ in atTop,
      I * (m k : ℝ) - I/4*(2:ℝ)^(k+1) - τ*streamWalk 1 x (2^(k+1)) ≤ 0) :
    ∀ᵐ x ∂canonicalWalk, ∃ C : ℝ, 0 < C ∧ ∀ k t : ℕ, 2^k < t → t ≤ 2^(k+1) →
      I*blockCount m (k+1) t - I/4*(t:ℝ) - τ*streamWalk 1 x t ≤ C*((k:ℝ)+1) := by
  obtain ⟨D,hD,hd⟩ := balanced_drawdown m hm hI τ h
  filter_upwards [he,hd] with x hx hx'
  obtain ⟨n,hn⟩ := eventually_atTop.mp hx
  obtain ⟨p,hp⟩ := eventually_atTop.mp hx'
  obtain ⟨j,_,hj⟩ := exists_max_image (range (n+p+1)) (blockSup m I τ x) (by simp)
  let C := max (2*D) (blockSup m I τ x j)
  have hC : 2*D ≤ C := le_max_left _ _
  have hC' : 0 < C := lt_of_lt_of_le (by positivity) hC
  refine ⟨C,hC',?_⟩
  intro k t ha hb
  by_cases hk : n+p ≤ k
  · have hi := hp (k+1) (by omega) t (by simpa using ha) hb
    rw [blockCount_endpoint m hm (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hi
    refine hi.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (show 0 ≤ (k:ℝ)+1 by positivity))
    linarith only [hn k (by omega), mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) k)]
  · have hs : I*blockCount m (k+1) t - I/4*(t:ℝ) - τ*streamWalk 1 x t ≤ blockSup m I τ x k := by
      unfold blockSup
      refine le_peak _ (fun u => I*blockCount m (k+1) u - I/4*(u:ℝ) - τ*streamWalk 1 x u) (t := t) ?_
      exact mem_Icc.mpr ⟨ha,hb⟩
    exact hs.trans ((hj k (mem_range.mpr (by omega))).trans
      ((le_max_right (2*D) _).trans (le_mul_of_one_le_right hC'.le (by simp))))

end Irregular
