import BlockCells
import DriftBudget

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- The scale stream runs from zero, while the information stream starts
    after b. The bound also holds when no observations have yet occurred. -/
theorem block_motion_max (O : Set ℕ) (b : ℕ) (a : ℝ) {τ z : ℝ} (ht : 0 < τ)
    (hz : 0 < z) {n : ℕ} (hn : 0 < n) :
    canonicalWalk.real {x | ∃ t : ℕ, 0 < t ∧ t ≤ n ∧
        z < blockMotion (observationCount O) b a τ t x} ≤
      4 * exp (-(z^2)/(2*((a^2+τ^2)*n))) := by
  let X := blockMotion (observationCount O) b a τ
  have hp : ∀ t ∈ Icc (1:ℕ) n, 0 < t := fun _ h => (mem_Icc.mp h).1
  have H := block_clock (observationCount O) b a τ (observationCount_mono O) ht _ hp
  have hmem : n ∈ Icc (1:ℕ) n := mem_Icc.mpr ⟨hn, le_rfl⟩
  have he : {x | ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ z < X t x} ⊆
      {x | ∃ t ∈ Icc (1:ℕ) n, z < X t x} := by
    rintro x ⟨t,h₁,h₂,h₃⟩
    exact ⟨t, mem_Icc.mpr ⟨h₁,h₂⟩, h₃⟩
  have hr := first_crossing_bound canonicalWalk (Icc 1 n) X n z H.meas
    (fun t h => H.indep t h n hmem (mem_Icc.mp h).2)
    (fun t h => gaussian_nonnegative_half _ (H.inc t h n hmem (mem_Icc.mp h).2))
  have hv : ((blockVariance (observationCount O) b a τ n).toNNReal : ℝ) ≤
      (a^2+τ^2)*n := by
    rw [Real.coe_toNNReal _ (H.pos n hmem).le]
    exact (block_variance_bounds _ b a τ (observationCount_mono O) (observationCount_le O) n).2
  have hu := gaussian_abs_increment canonicalWalk hz (by positivity) hv (H.law n hmem)
  have hsub : {x | z < X n x} ⊆ {x | z < |X n x|} :=
    fun x h => (show z < X n x from h).trans_le (le_abs_self _)
  refine ((measureReal_mono he).trans hr).trans ?_
  exact (mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans hu)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem general_early (q : Resets) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ i : ℕ in atTop, √(log (i:ℝ))*√(lastDate q i:ℝ) ≤ √c*(q.s i:ℝ))
    (O : Set ℕ) (a : ℝ) {τ d K : ℝ} (ht : 0 < τ) (hd : 0 < d)
    (hk : 1 ≤ K) (hb : 64*c*(a^2+τ^2) ≤ d^2*K) :
    Summable fun i => canonicalWalk.real {x | ∃ t : ℕ, 0 < t ∧ K*t ≤ (lastDate q i:ℝ) ∧
      d*(q.s i:ℝ)/2 < blockMotion (observationCount O) (q.s i-1) a τ t x} := by
  have hsum : Summable fun i : ℕ => 1/(i:ℝ)^8 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hK : 0 < K := zero_lt_one.trans_le hk
  refine (hsum.mul_left 4).of_norm_bounded_eventually_nat ?_
  filter_upwards [hs, eventually_gt_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop K)] with i h hi hKi
  have hsi : 0 < (q.s i:ℝ) := Nat.cast_pos.mpr (block_bounds q i).1
  have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
  have hl := Real.log_pos hi'
  have hK' : K ≤ (lastDate q i:ℝ) :=
    hKi.trans (Nat.cast_le.mpr ((q.mono.id_le i).trans (block_bounds q i).2))
  let n := ⌊(lastDate q i:ℝ)/K⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ hK).mpr (by rwa [one_mul]))
  have hn' : (n:ℝ)*K ≤ (lastDate q i:ℝ) :=
    (le_div_iff₀ hK).mp (Nat.floor_le (by positivity))
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hmax := block_motion_max O (q.s i-1) a ht
    (by positivity : 0 < d*(q.s i:ℝ)/2) hn
  refine le_trans ((measureReal_mono ?_).trans hmax) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · rintro x ⟨t,h₁,h₂,h₃⟩
    exact ⟨t,h₁,Nat.le_floor ((le_div_iff₀ hK).mpr (by rwa [mul_comm])),h₃⟩
  have hs' := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt hc.le] at hs'
  have hv : 64*(a^2+τ^2)*log (i:ℝ)*n ≤ d^2 * (q.s i:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hK
    calc
      _ = 64*(a^2+τ^2)*(log (i:ℝ) * ((n:ℝ)*K)) := by ring
      _ ≤ 64*(a^2+τ^2)*(c*(q.s i:ℝ)^2) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hn' hl.le).trans hs') (by positivity)
      _ = (64*c*(a^2+τ^2)) * (q.s i:ℝ)^2 := by ring
      _ ≤ d^2*K*(q.s i:ℝ)^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ = _ := by ring
  have he : -((d*(q.s i:ℝ)/2)^2)/(2*((a^2+τ^2)*n)) ≤ -(8*log (i:ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv]
  refine (Real.exp_le_exp.mpr he).trans_eq ?_
  rw [Real.exp_neg, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans hi'), one_div]

end Irregular
