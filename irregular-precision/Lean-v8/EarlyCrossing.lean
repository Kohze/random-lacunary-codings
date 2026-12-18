import BlockCells
import ResetSize

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

/-- First-crossing reflection followed by a single endpoint Chernoff
bound. The first crossing may occur at the endpoint itself. -/
theorem negative_walk_max {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    canonicalWalk.real {x | ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ z < -streamWalk 1 x t} ≤
      2 * exp (-(z^2)/(2*n)) := by
  let X := blockMotion (fun _ => 0) 0 0 1
  have ht : ∀ t ∈ Icc (1:ℕ) n, 0 < t := fun _ h => (mem_Icc.mp h).1
  have H := block_clock (fun _ => 0) 0 0 1 monotone_const zero_lt_one _ ht
  have hn' : n ∈ Icc (1:ℕ) n := mem_Icc.mpr ⟨hn,le_rfl⟩
  have he : {x | ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ z < -streamWalk 1 x t} ⊆
      {x | ∃ t ∈ Icc (1:ℕ) n, z < X t x} := by
    rintro x ⟨t,ht',htn,h⟩
    exact ⟨t,mem_Icc.mpr ⟨ht',htn⟩,by simpa [X,blockMotion] using h⟩
  have hr := first_crossing_bound canonicalWalk (Icc 1 n) X n z H.meas
    (fun t h => H.indep t h n hn' (mem_Icc.mp h).2)
    (fun t h => gaussian_nonnegative_half _ (H.inc t h n hn' (mem_Icc.mp h).2))
  refine ((measureReal_mono he).trans hr).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hl : HasLaw (X n) (gaussianReal 0 (n:NNReal)) canonicalWalk := by
    simpa [blockVariance,X] using H.law n hn'
  have hi : Integrable (fun x => exp ((z/n) * X n x)) canonicalWalk := by
    rw [← mgf_pos_iff,mgf_gaussianReal hl]
    exact Real.exp_pos _
  have hu := measure_ge_le_exp_cgf z (show 0 ≤ z/(n:ℝ) by positivity) hi
  rw [cgf_gaussianReal hl,zero_mul,zero_add,NNReal.coe_natCast] at hu
  refine (measureReal_mono (show {x | z < X n x} ⊆ {x | z ≤ X n x}
    from fun x h => (show z < X n x from h).le)).trans (hu.trans_eq ?_)
  congr 1
  field_simp
  ring

theorem early_crossing_bound (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    ∀ᶠ i : ℕ in atTop,
      canonicalWalk.real {x | ∃ t : ℕ, 0 < t ∧ t ≤ lastDate q i ∧
        (q.s i:ℝ)/2 < -streamWalk 1 x t} ≤ 2 * (1/(i:ℝ)^8) := by
  filter_upwards [reset_size q hrec,eventually_gt_atTop 1] with i hs hi
  have hp : 1 < (i:ℝ) := by exact_mod_cast hi
  have hl := Real.log_pos hp
  have hn := (block_bounds q i).1.trans_le (block_bounds q i).2
  have hz : 0 < (q.s i:ℝ)/2 := div_pos (Nat.cast_pos.mpr (block_bounds q i).1) two_pos
  refine (negative_walk_max hn hz).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hh := pow_le_pow_left₀ (by positivity) hs.1 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  have hc : -(((q.s i:ℝ)/2)^2)/(2*(lastDate q i:ℝ)) ≤ -((8:ℝ)*log (i:ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (Real.exp_le_exp.mpr hc).trans_eq ?_
  rw [Real.exp_neg,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans hp),one_div]

/-- The entire prefix below each reset endpoint, including the early
dates excluded from the late-band criterion, is controlled by one
summable error probability per block. -/
theorem early_crossing (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    Summable fun i => canonicalWalk.real {x | ∃ t : ℕ, 0 < t ∧ t ≤ lastDate q i ∧
      (q.s i:ℝ)/2 < -streamWalk 1 x t} := by
  have hs : Summable fun i : ℕ => 1/(i:ℝ)^8 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine (hs.mul_left 2).of_norm_bounded_eventually_nat ?_
  filter_upwards [early_crossing_bound q hrec] with i hi
  rwa [Real.norm_of_nonneg measureReal_nonneg]

end Irregular
