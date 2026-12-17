import DyadicWalk
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Summing all dyadic blocks starting at any prescribed integer n.
The same exceptional event works for every later observation interval. -/
theorem dyadic_walk_tail (W : ℕ → Ω → ℝ) (B : Ω → ℝ → ℝ)
    {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ≥ n, μ.real (badWalkBlock W B i) ≤ C * (i:ℝ)^(-(0.2:ℝ))) :
    μ.real {ω | ∃ j : ℕ, n ≤ j ∧ ∃ t : ℝ, |t-j| ≤ 1 ∧
      4 * (n:ℝ)^(-(0.14:ℝ)) < |W j ω / √(j:ℝ) - B ω t / √t|} ≤
      C * (n:ℝ)^(-(0.2:ℝ)) * (1 - (2:ℝ)^(-(0.2:ℝ)))⁻¹ := by
  let F (k : ℕ) := badWalkBlock W B (2^k*n)
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk (k : ℕ) : n ≤ 2^k*n := Nat.le_mul_of_pos_left n (by positivity)
  refine le_trans (measureReal_mono (s₂ := ⋃ k, F k) ?_) ?_
  · rintro ω ⟨j,hj,t,ht,hbad⟩
    have h1 : 1 ≤ (j:ℝ)/n := (one_le_div hn0).mpr (Nat.cast_le.mpr hj)
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near h1 (show 1 < (2:ℝ) by norm_num)
    have hlow : 2^k*n ≤ j := by exact_mod_cast (le_div_iff₀ hn0).mp hk
    have hhigh : j ≤ 2*(2^k*n) := by
      rw [div_lt_iff₀ hn0, pow_succ', mul_assoc] at hk'
      exact_mod_cast hk'.le
    refine mem_iUnion.mpr ⟨k,j,hlow,hhigh,t,ht,lt_of_le_of_lt ?_ hbad⟩
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hn0
      (Nat.cast_le.mpr (hnk k)) (by norm_num)) (by norm_num)
  let r := (2:ℝ)^(-(0.2:ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let a := C * (n:ℝ)^(-(0.2:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : Summable (fun k : ℕ => a * r^k) := (summable_geometric_of_lt_one hr hr').mul_left a
  have bound (k : ℕ) : μ (F k) ≤ ENNReal.ofReal (a * r^k) := by
    rw [← ofReal_measureReal (μ := μ) (s := F k)]
    apply ENNReal.ofReal_le_ofReal
    refine (h _ (hnk k)).trans (le_of_eq ?_)
    unfold a r
    push_cast
    rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (k:ℝ), rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hsum := (measure_iUnion_le F).trans (ENNReal.tsum_le_tsum bound)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ha (pow_nonneg hr k)) hs,
    tsum_mul_left, tsum_geometric_of_lt_one hr hr'] at hsum
  exact ENNReal.toReal_le_of_le_ofReal (by exact mul_nonneg ha (inv_nonneg.mpr (sub_nonneg.mpr hr'.le))) hsum

/-- All-time transfer from the duration law and a uniform bound on the
exceptions for oscillation and amplitude on every sufficiently late block. -/
theorem embedded_walk_tail (W : ℕ → Ω → ℝ) (B : Ω → ℝ → ℝ) (U : ℕ → Ω → ℝ)
    (hu : ∀ i, Measurable (U i)) (hi : iIndepFun U μ)
    (hL : ∀ i, MemLp (fun ω => U i ω - 1) 2 μ)
    (hmean : ∀ i, ∫ ω, U i ω - 1 ∂μ = 0)
    {V : ℝ} (hv : 0 ≤ V) (hV : ∀ i, (∫ ω, (U i ω - 1)^2 ∂μ) ≤ V)
    (hembed : ∀ᵐ ω ∂μ, ∀ j, W j ω = B ω (∑ i ∈ Finset.range j, U i ω))
    {n : ℕ} (hn : 2 ≤ n) (E : ℕ → Set Ω) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ k ≥ n, μ.real (E k) ≤ C * (k:ℝ)^(-(0.2:ℝ)))
    (hosc : ∀ k ≥ n, ∀ ω ∉ E k, ∀ j : ℕ, k ≤ j → j ≤ 2*k → ∀ t : ℝ,
      |t-j| ≤ (k:ℝ)^(0.6:ℝ)+1 → |B ω t - B ω j| ≤ (k:ℝ)^(0.36:ℝ))
    (hamp : ∀ k ≥ n, ∀ ω ∉ E k, ∀ j : ℕ, k ≤ j → j ≤ 2*k → |B ω j| ≤ (k:ℝ)^(0.6:ℝ)) :
    μ.real {ω | ∃ j : ℕ, n ≤ j ∧ ∃ t : ℝ, |t-j| ≤ 1 ∧
      4 * (n:ℝ)^(-(0.14:ℝ)) < |W j ω / √(j:ℝ) - B ω t / √t|} ≤
      (2*V+C) * (n:ℝ)^(-(0.2:ℝ)) * (1 - (2:ℝ)^(-(0.2:ℝ)))⁻¹ := by
  apply dyadic_walk_tail μ W B hn (by positivity)
  intro k hk
  rw [add_mul]
  exact (dyadic_walk_bound μ W B U hu hi hL hmean hV hembed (hn.trans hk) (E k)
    (hosc k hk) (hamp k hk)).trans (add_le_add le_rfl (he k hk))

end Lacunary
