import CycleClock
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Dyadic transfer from a walk embedded at random times to the same path
sampled near a deterministic integer. Only the clock uses independence.
The two Brownian path estimates are separate inputs. -/
open MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section
namespace Lacunary

/-- On one block the path oscillation and the value at the integer
suffice for uniform control after changing the normalization. -/
theorem dyadic_normalization {n j t x y z : ℝ} (hn : 2 ≤ n) (hj : n ≤ j)
    (ht : |t-j| ≤ 1) (hx : |x-z| ≤ n^(0.36:ℝ))
    (hy : |y-z| ≤ n^(0.36:ℝ)) (hz : |z| ≤ n^(0.6:ℝ)) :
    |x / √j - y / √t| ≤ 4 * n^(-(0.14:ℝ)) := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hj0 : 0 < j := hn0.trans_le hj
  have ht1 : 1 ≤ t := by linarith [(abs_le.mp ht).1]
  have ht0 : 0 < t := by linarith
  have ht' : 1 ≤ √t := by simpa using sqrt_le_sqrt ht1
  have hj' : 0 < √j := sqrt_pos.2 hj0
  have hxy : |x-y| ≤ 2*n^(0.36:ℝ) := by
    linarith [abs_sub_le x z y, abs_sub_comm y z]
  have hy' : |y| ≤ 2*n^(0.6:ℝ) := by
    have := rpow_le_rpow_of_exponent_le hn1 (show (0.36:ℝ) ≤ 0.6 by norm_num)
    linarith [ 
      show |y| ≤ |y-z| + |z| by simpa using abs_sub_le y z 0]
  have hs : |√t-√j| * √j ≤ 1 := by
    calc
      _ ≤ |√t-√j| * (√t+√j) := by gcongr; exact le_add_of_nonneg_left (sqrt_nonneg _)
      _ = |t-j| := by
        rw [← abs_of_nonneg (show 0 ≤ √t+√j by positivity), ← abs_mul, show (√t - √j) * (√t + √j) = (√t)^2 - (√j)^2 by ring,
          sq_sqrt ht0.le, sq_sqrt hj0.le]
      _ ≤ 1 := ht
  have hpow : n^(0.6:ℝ) ≤ n^(0.36:ℝ) * √j := by
    calc
      _ ≤ n^((0.36:ℝ) + 1/2) := rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n^(0.36:ℝ) * √n := by rw [rpow_add hn0, sqrt_eq_rpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hj) (by positivity)
  have he : |y * (√t-√j) / √t| ≤ 2*n^(0.36:ℝ) := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg t), abs_mul]
    refine le_trans (div_le_self (by positivity) ht') ?_
    apply le_of_mul_le_mul_right _ hj'
    rw [mul_assoc, mul_assoc]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans
      (hy'.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
  have heq : (x / √j - y / √t) * √j = x-y + y*(√t-√j)/√t := by
    have : 0 < √t := sqrt_pos.2 ht0
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hj'
  calc
    _ = |x-y + y*(√t-√j)/√t| := by rw [← heq, abs_mul, abs_of_pos hj']
    _ ≤ 4 * n^(0.36:ℝ) := by linarith [abs_add_le (x-y) (y*(√t-√j)/√t)]
    _ = 4 * n^(-(0.14:ℝ)) * √n := by
      rw [mul_assoc, sqrt_eq_rpow, ← rpow_add hn0]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hj) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Bad approximation anywhere on a dyadic block of integer times.
The walk W is in units of its standard deviation. -/
def badWalkBlock (W : ℕ → Ω → ℝ) (B : Ω → ℝ → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j : ℕ, n ≤ j ∧ j ≤ 2*n ∧ ∃ t : ℝ, |t-j| ≤ 1 ∧
    4 * (n:ℝ)^(-(0.14:ℝ)) < |W j ω / √(j:ℝ) - B ω t / √t|}

/-- The clock contributes at most 2 V n^(-1/5). Oscillation and amplitude
are allowed to fail on a common exceptional set E. No independence between
the path and its clock is needed. -/
theorem dyadic_walk_bound (W : ℕ → Ω → ℝ) (B : Ω → ℝ → ℝ) (U : ℕ → Ω → ℝ)
    (hu : ∀ i, Measurable (U i)) (hi : iIndepFun U μ)
    (hL : ∀ i, MemLp (fun ω => U i ω - 1) 2 μ)
    (hmean : ∀ i, ∫ ω, U i ω - 1 ∂μ = 0)
    {V : ℝ} (hV : ∀ i, (∫ ω, (U i ω - 1)^2 ∂μ) ≤ V)
    (hembed : ∀ᵐ ω ∂μ, ∀ j, W j ω = B ω (∑ i ∈ Finset.range j, U i ω))
    {n : ℕ} (hn : 2 ≤ n) (E : Set Ω)
    (hosc : ∀ ω ∉ E, ∀ j : ℕ, n ≤ j → j ≤ 2*n → ∀ t : ℝ,
      |t-j| ≤ (n:ℝ)^(0.6:ℝ)+1 → |B ω t - B ω j| ≤ (n:ℝ)^(0.36:ℝ))
    (hamp : ∀ ω ∉ E, ∀ j : ℕ, n ≤ j → j ≤ 2*n → |B ω j| ≤ (n:ℝ)^(0.6:ℝ)) :
    μ.real (badWalkBlock W B n) ≤ 2 * V * (n:ℝ)^(-(0.2:ℝ)) + μ.real E := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let X (i : ℕ) (ω : Ω) := U i ω - 1
  let d := (n:ℝ)^(0.6:ℝ)
  let F := {ω | ∃ j ≤ 2*n, d ≤ |∑ i ∈ Finset.range j, X i ω|}
  have hx : ∀ i, Measurable (X i) := fun i => (hu i).sub measurable_const
  have hix : iIndepFun X μ := hi.comp (fun _ x => x - 1) (fun _ => measurable_id.sub measurable_const)
  have hd : 0 < d := by unfold d; positivity
  have hf : μ.real F ≤ 2 * V * (n:ℝ)^(-(0.2:ℝ)) := by
    refine (centered_maximal_bound μ X hx hix hL hmean hV (2*n) hd).trans (le_of_eq ?_)
    unfold d
    rw [← rpow_natCast ((n:ℝ)^(0.6:ℝ)) 2, ← rpow_mul hp.le]
    push_cast
    rw [show -(0.2:ℝ) = 1 - 0.6*2 by norm_num, rpow_sub hp, rpow_one]
    ring
  have hsub : badWalkBlock W B n ≤ᵐ[μ] F ∪ E := by
    filter_upwards [hembed] with ω hw
    rintro ⟨j,hj,hj',t,ht,hbad⟩
    by_cases h : ω ∈ E
    · exact Or.inr h
    left
    by_contra hf'
    have hc : |(∑ i ∈ Finset.range j, U i ω) - (j:ℝ)| < d := by
      have hh : |∑ i ∈ Finset.range j, X i ω| < d :=
        lt_of_not_ge fun hge => hf' ⟨j,hj',hge⟩
      simpa [X, Finset.sum_sub_distrib] using hh
    have hx' : |W j ω - B ω j| ≤ (n:ℝ)^(0.36:ℝ) := by
      rw [hw]
      exact hosc ω h j hj hj' _ (hc.le.trans (le_add_of_nonneg_right zero_le_one))
    have hy := hosc ω h j hj hj' t (ht.trans (le_add_of_nonneg_left hd.le))
    exact not_lt_of_ge (dyadic_normalization hn' (Nat.cast_le.mpr hj) ht hx' hy
      (hamp ω h j hj hj')) hbad
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le F E).trans (add_le_add hf le_rfl))

end Lacunary
