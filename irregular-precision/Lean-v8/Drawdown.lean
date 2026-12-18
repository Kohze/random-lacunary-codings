import CanonicalWalk
import PieceWalk
import Increment

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Choose a fixed exponential tilt that cancels the variance cost against
    the linear drift, uniformly in the suffix length r, including zero. -/
private theorem suffix_tail {Y : Ω → ℝ} {v : NNReal} {c D r : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hlaw : HasLaw Y (gaussianReal 0 v) μ)
    (hv : (v : ℝ) ≤ D * r) (i : ℕ) :
    μ.real {ω | c*r + D/c * (i:ℝ) ≤ Y ω} ≤ exp (-2 * (i:ℝ)) := by
  have hi : Integrable (fun ω => exp (2*c/D * Y ω)) μ := by
    rw [← mgf_pos_iff, mgf_gaussianReal hlaw]
    exact exp_pos _
  have h := measure_ge_le_exp_cgf (c*r + D/c * (i:ℝ)) (show 0 ≤ 2*c/D by positivity) hi
  rw [cgf_gaussianReal hlaw, zero_mul, zero_add] at h
  refine h.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ -(2*c/D)*(c*r + D/c * (i:ℝ)) + D*r*(2*c/D)^2/2 := by gcongr
    _ = _ := by field_simp; ring

/-- Uniform drawdown on a dyadic block. Only the one-dimensional laws of
    the reversed increments enter the bound. -/
theorem gaussian_drawdown (X Y : ℕ → ℕ → Ω → ℝ) (v : ℕ → ℕ → NNReal)
    {K c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (h : ∀ᶠ i : ℕ in atTop, ∀ t : ℕ, 2^(i-1) < t → t ≤ 2^i →
      HasLaw (Y i t) (gaussianReal 0 (v i t)) μ ∧
      (v i t : ℝ) ≤ D * ((2:ℝ)^i - t) ∧
      ∀ ω, X i t ω - X i (2^i) ω ≤ K - c*((2:ℝ)^i - t) + Y i t ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop, ∀ t : ℕ,
      2^(i-1) < t → t ≤ 2^i → X i t ω ≤ X i (2^i) ω + C*((i:ℝ)+1) := by
  let C := |K| + D/c
  let E := fun i t : ℕ => {ω | X i (2^i) ω + C*((i:ℝ)+1) < X i t ω}
  let W : ℕ → Finset ℕ := fun i => Ioc (2^(i-1)) (2^i)
  have hsum : Summable fun i => μ.real (⋃ t ∈ W i, E i t) := by
    apply summable_exp_neg_nat.of_norm_bounded_eventually_nat
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hp : (2:ℝ)^i ≤ exp (i:ℝ) := by
      have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h2 i
    have hw : ((W i).card : ℝ) ≤ (2:ℝ)^i := by
      unfold W
      rw [Nat.card_Ioc]
      exact_mod_cast Nat.sub_le (2^i) (2^(i-1))
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ W i, exp (-2*(i:ℝ)) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ha,hb⟩ := mem_Ioc.mp ht
        obtain ⟨hl,hv,hx⟩ := hi t ha hb
        refine (measureReal_mono ?_).trans (suffix_tail μ hc hD hl hv i)
        intro ω hω
        change X i (2^i) ω + C*((i:ℝ)+1) < X i t ω at hω
        change c*((2:ℝ)^i - t) + D/c * (i:ℝ) ≤ Y i t ω
        unfold C at hω
        linarith [hx ω, le_abs_self K, show 0 ≤ |K| * (i:ℝ) by positivity,
          show 0 < D/c by positivity]
      _ = ((W i).card : ℝ) * exp (-2*(i:ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ exp (i:ℝ) * exp (-2*(i:ℝ)) := mul_le_mul_of_nonneg_right (hw.trans hp) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hs := hsum.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with i hi t ha hb
  exact le_of_not_gt fun he => hi (Set.mem_iUnion₂.mpr ⟨t,mem_Ioc.mpr ⟨ha,hb⟩,he⟩)

/-- For a deterministic masked count with positive suffix drift, the
    maximum of the Gaussian score exceeds its endpoint by O(i+1) a.s. -/
theorem walk_drawdown (count : ℕ → ℕ → ℝ) (I χ τ : ℝ) {K c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ i : ℕ in atTop, ∀ t : ℕ, 2^(i-1) < t → t ≤ 2^i →
      (χ+c)*((2:ℝ)^i - t) - K ≤ I*(count i (2^i) - count i t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂canonicalWalk, ∀ᶠ i : ℕ in atTop, ∀ t : ℕ,
      2^(i-1) < t → t ≤ 2^i →
      I*count i t - χ*(t:ℝ) - τ*streamWalk 1 ω t ≤
        I*count i (2^i) - χ*(2:ℝ)^i - τ*streamWalk 1 ω (2^i) + C*((i:ℝ)+1) := by
  let X := fun (i t : ℕ) (ω : ℕ → ℝ) => I*count i t - χ*(t:ℝ) - τ*streamWalk 1 ω t
  let Y := fun (i t : ℕ) (ω : ℕ → ℝ) => τ*(streamWalk 1 ω (2^i) - streamWalk 1 ω t)
  let v := fun i t : ℕ => NNReal.mk (τ^2) (sq_nonneg _) * ((2^i - t : ℕ) : NNReal)
  have h : ∀ᶠ i : ℕ in atTop, ∀ t : ℕ, 2^(i-1) < t → t ≤ 2^i →
      HasLaw (Y i t) (gaussianReal 0 (v i t)) canonicalWalk ∧
      (v i t : ℝ) ≤ (τ^2+1) * ((2:ℝ)^i - t) ∧
      ∀ ω, X i t ω - X i (2^i) ω ≤ K - c*((2:ℝ)^i - t) + Y i t ω := by
    filter_upwards [hs] with i hi t ha hb
    refine ⟨?_,?_,?_⟩
    · have hl := gaussianReal_const_mul (streamWalk_increment_law canonical_measurable
        canonical_independent canonical_law 1 t (2^i) hb) τ
      rw [mul_zero] at hl
      exact hl
    · unfold v
      rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hb, Nat.cast_pow, Nat.cast_ofNat]
      have ht : (t:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hb
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr ht)
    · intro ω
      unfold X Y
      rw [Nat.cast_pow, Nat.cast_ofNat]
      linarith only [hi t ha hb]
  simpa only [X, Nat.cast_pow, Nat.cast_ofNat] using
    gaussian_drawdown canonicalWalk X Y v hc (show 0 < τ^2+1 by positivity) h

end Irregular
