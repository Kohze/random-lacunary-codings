import Increment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

private theorem piece_weight_summable {c : ℝ} (hc : 0 < c) :
    Summable fun l : ℕ => (2:ℝ)^l * exp (-c*((l:ℝ)+1)^2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_exp_neg_nat.mul_left (exp (1/c)))
  intro l
  have hp : (2:ℝ)^l ≤ exp (l:ℝ) := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h l
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have h : 2*((l:ℝ)+1) - c*((l:ℝ)+1)^2 ≤ 1/c := by
    rw [le_div_iff₀ hc]
    nlinarith [sq_nonneg (c*((l:ℝ)+1) - 1)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → Ω → ℝ)

/-- A union bound over all integer dates of each dyadic epoch, including
    the right endpoint, followed by the first Borel–Cantelli lemma.
    The deviations need not be independent across dates or epochs. -/
theorem piece_chance {C K c : ℝ} (hc : 0 < c)
    (htail : ∀ l t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      μ.real {ω | C*((l:ℝ)+1)*2^((l:ℝ)*(17/40)) < |A l t ω|} ≤
        K * exp (-c*((l:ℝ)+1)^2)) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |A l t ω| ≤ C*((l:ℝ)+1)*2^((l:ℝ)*(17/40)) := by
  let E := fun l t : ℕ => {ω | C*((l:ℝ)+1)*2^((l:ℝ)*(17/40)) < |A l t ω|}
  let W : ℕ → Finset ℕ := fun l => Icc (2^l) (2^(l+1))
  have hsum : Summable fun l => μ.real (⋃ t ∈ W l, E l t) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
      ((piece_weight_summable hc).mul_left (2*|K|))
    intro l
    have hw : ((W l).card : ℝ) ≤ 2 * (2:ℝ)^l := by
      have hp : 0 < (2:ℕ)^l := by positivity
      have h : (W l).card ≤ 2 * 2^l := by
        rw [show W l = Icc (2^l) (2^(l+1)) by rfl, Nat.card_Icc, pow_succ]
        omega
      exact_mod_cast h
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ W l, |K| * exp (-c*((l:ℝ)+1)^2) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ha,hb⟩ := mem_Icc.mp ht
        exact (htail l t ha hb).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
      _ = ((W l).card : ℝ) * (|K| * exp (-c*((l:ℝ)+1)^2)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2:ℝ)^l * (|K| * exp (-c*((l:ℝ)+1)^2)) := by gcongr
      _ = _ := by ring
  have hs := hsum.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with l hl t ha hb
  exact le_of_not_gt fun he => hl (Set.mem_iUnion₂.mpr ⟨t,mem_Icc.mpr ⟨ha,hb⟩,he⟩)

/-- The variance proxy exponent 17/20 is twice the fluctuation exponent. -/
theorem piece_chance_subgaussian {C K D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (htail : ∀ l t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) → ∀ x : ℝ, 0 < x →
      μ.real {ω | x < |A l t ω|} ≤ K * exp (-(x^2)/(D*2^((l:ℝ)*(17/20))))) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |A l t ω| ≤ C*((l:ℝ)+1)*2^((l:ℝ)*(17/40)) := by
  apply piece_chance μ A (C := C) (K := K) (show 0 < C^2 / D by positivity)
  intro l t ha hb
  refine (htail l t ha hb _ (by positivity)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (l:ℝ)*(17/40)*((2:ℕ):ℝ) = l*(17/20:ℝ) by norm_num; ring]
  congr 2
  field_simp

/-- Gaussian increments are allowed to have zero variance. -/
theorem piece_chance_gaussian (v : ℕ → ℕ → NNReal) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hv : ∀ l t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) → (v l t : ℝ) ≤ D*2^((l:ℝ)*(17/20)))
    (hlaw : ∀ l t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) → HasLaw (A l t) (gaussianReal 0 (v l t)) μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |A l t ω| ≤ C*((l:ℝ)+1)*2^((l:ℝ)*(17/40)) := by
  apply piece_chance_subgaussian μ A (K := 2) hC (show 0 < 2*D by positivity)
  intro l t ha hb x hx
  rw [mul_assoc 2 D]
  exact gaussian_abs_increment μ hx (by positivity) (hv l t ha hb) (hlaw l t ha hb)

end Irregular
