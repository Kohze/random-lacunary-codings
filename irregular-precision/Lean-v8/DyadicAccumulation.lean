import Mathlib.Analysis.PSeries

open Filter Real Finset
noncomputable section
namespace Irregular

/-- A geometric bound on the oscillation from each left endpoint controls
    the whole prefix, including all dates before the bound first holds. -/
theorem dyadic_geometric_accumulation (f : ℕ → ℝ) {A r : ℝ} (hA : 0 ≤ A) (hr : 1 < r)
    (h : ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |f t - f (2^l)| ≤ A * r^l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, t ≤ 2^(l+1) → |f t| ≤ K * r^l := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  obtain ⟨s, _, hs⟩ := exists_max_image (range (2^m+1)) (fun t => |f t|) (by simp)
  let B := |f s| + A/(r-1)
  have hr' := sub_pos.mpr hr
  have hr0 : 0 < r := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hstep : A + B ≤ B * r := by
    have hab : A / (r-1) ≤ B := le_add_of_nonneg_left (abs_nonneg _)
    linarith only [(div_le_iff₀ hr').mp hab]
  have bound (l : ℕ) (hl : m ≤ l) : ∀ t : ℕ, t ≤ 2^l → |f t| ≤ B * r^l := by
    induction l, hl using Nat.le_induction with
    | base =>
      intro t ht
      have hu : |f t| ≤ |f s| := hs t (mem_range.mpr (Nat.lt_succ_of_le ht))
      have hv : |f s| ≤ B := le_add_of_nonneg_right (by positivity)
      exact hu.trans (hv.trans (le_mul_of_one_le_right hB (one_le_pow₀ hr.le)))
    | succ l hl ih =>
      intro t ht
      rcases le_total t (2^l) with hsmall | hlarge
      · exact (ih t hsmall).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr.le (Nat.le_succ _)) hB)
      calc
        |f t| = |(f t - f (2^l)) + f (2^l)| := by rw [sub_add_cancel]
        _ ≤ |f t - f (2^l)| + |f (2^l)| := abs_add_le _ _
        _ ≤ A * r^l + B * r^l := add_le_add (hm l hl t hlarge ht) (ih _ le_rfl)
        _ = (A+B) * r^l := (add_mul _ _ _).symm
        _ ≤ B * r * r^l := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = B * r^(l+1) := by rw [mul_assoc, pow_succ']
  refine ⟨B*r, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m] with l hl t ht
  rw [mul_assoc, ← pow_succ']
  exact bound (l+1) (Nat.le_succ_of_le hl) t ht

/-- The endpoint and within-piece exponents are both strictly below 11/25.
    The gap 11/25 - 17/40 = 3/200 absorbs the linear dyadic factor. -/
theorem dyadic_accumulation (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, 2^l ≤ t → t ≤ 2^(l+1) →
      |f t - f (2^l)| ≤ (2:ℝ)^((l:ℝ)*(21/50)) + C*((l:ℝ)+1)*(2:ℝ)^((l:ℝ)*(17/40))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, t ≤ 2^(l+1) →
      |f t| ≤ K * (2:ℝ)^((l:ℝ)*(11/25)) := by
  let q := (2:ℝ)^((3:ℝ)/200)
  let r := (2:ℝ)^((11:ℝ)/25)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq0 : 0 < q := by linarith
  have hrpow (l : ℕ) : r^l = (2:ℝ)^((l:ℝ)*(11/25)) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm]
  have hlim : Tendsto (fun l : ℕ => ((l:ℝ)+1) / q^l) atTop (nhds 0) := by
    have ht := fun k : ℕ => tendsto_pow_const_div_const_pow_of_one_lt k hq
    simpa only [pow_one, pow_zero, add_div, zero_add] using (ht 1).add (ht 0)
  simp_rw [← hrpow]
  refine dyadic_geometric_accumulation f (show 0 ≤ 1+C by positivity) hr ?_
  filter_upwards [h, hlim.eventually (gt_mem_nhds zero_lt_one)] with l hl hq' t hlt htu
  have hlin : (l:ℝ)+1 ≤ q^l := by
    change ((l:ℝ)+1) / q^l < 1 at hq'
    rw [div_lt_iff₀ (by positivity), one_mul] at hq'
    exact hq'.le
  have h₁ : (2:ℝ)^((l:ℝ)*(21/50)) ≤ r^l := by
    rw [hrpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have h₂ : ((l:ℝ)+1)*(2:ℝ)^((l:ℝ)*(17/40)) ≤ r^l := by
    refine (mul_le_mul_of_nonneg_right hlin (by positivity)).trans_eq ?_
    rw [hrpow]
    unfold q
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  apply (hl t hlt htu).trans
  rw [add_mul, one_mul, mul_assoc C]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hC)

end Irregular
